module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random colours with a real parameter

Independent random colours from `k` colours can be drawn one after the other: with `t = 1 / k`, the
next colour is each of the colours used so far with probability `t`, and a new one with the
remaining probability. For a function `F` of the colours that depends only on which of them are
equal, the expectation is then defined for every real number `t`.

* `extend`: the expectation of `F` over `m` more colours, for a real `t`.
* `extend_eq_average`: for `t = 1 / k` this is the average over all choices from `k` colours.
* `extend_nonneg`: it is not negative as long as all the probabilities are not negative.
* `IsPoly.extend`: it is a polynomial in `t`.
* `run`: the same, starting without colours.
-/

@[expose] public section

namespace UnionWeight

open Finset

variable {v m : ℕ}

/-- A colour that does not occur in `c`. -/
def fresh (c : Fin v → ℕ) : ℕ := univ.sup c + 1

lemma fresh_notMem (c : Fin v → ℕ) : fresh c ∉ univ.image c := by
  simp only [mem_image, mem_univ, true_and, not_exists]
  intro i h
  have := le_sup (f := c) (mem_univ i)
  unfold fresh at h
  omega

/-- The colours `c` and one more colour `d`. -/
abbrev snoc (c : Fin v → ℕ) (d : ℕ) : Fin (v + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) c d

/-- The function depends only on which colours are equal. -/
def Invariant (F : (Fin v → ℕ) → ℝ) : Prop := ∀ (σ : Equiv.Perm ℕ) c, F (σ ∘ c) = F c

/-- The expectation of `F` over one more colour. -/
noncomputable def step (t : ℝ) (F : (Fin (v + 1) → ℕ) → ℝ) (c : Fin v → ℕ) : ℝ :=
  t * ∑ d ∈ univ.image c, F (snoc c d) + (1 - #(univ.image c) * t) * F (snoc c (fresh c))

/-- The expectation of `F` over `m` more colours. -/
noncomputable def extend (t : ℝ) : ∀ m {v : ℕ}, ((Fin (v + m) → ℕ) → ℝ) → (Fin v → ℕ) → ℝ
  | 0, _, F => F
  | m + 1, _, F => extend t m (step t F)

/-! ### Invariance -/

lemma Invariant.eq_of_notMem {F : (Fin (v + 1) → ℕ) → ℝ} (h : Invariant F) {c : Fin v → ℕ}
    {d d' : ℕ} (hd : d ∉ univ.image c) (hd' : d' ∉ univ.image c) :
    F (snoc c d) = F (snoc c d') := by
  simp only [mem_image, mem_univ, true_and, not_exists] at hd hd'
  rw [← h (Equiv.swap d d'), Fin.comp_snoc, Equiv.swap_apply_left]
  congr 2
  exact funext fun i ↦ Equiv.swap_apply_of_ne_of_ne (hd i) (hd' i)

lemma Invariant.step {F : (Fin (v + 1) → ℕ) → ℝ} (h : Invariant F) (t : ℝ) :
    Invariant (step t F) := by
  intro σ c
  have image : univ.image (σ ∘ c) = (univ.image c).image σ := image_image.symm
  have old (d : ℕ) : F (snoc (σ ∘ c) (σ d)) = F (snoc c d) := by
    rw [← h σ (snoc c d), Fin.comp_snoc]
  have new : F (snoc (σ ∘ c) (fresh (σ ∘ c))) = F (snoc c (fresh c)) := by
    rw [← old (fresh c)]
    refine h.eq_of_notMem (fresh_notMem _) ?_
    rw [image, σ.injective.mem_finset_image]
    exact fresh_notMem c
  simp only [UnionWeight.step]
  rw [new, image, sum_image σ.injective.injOn, card_image_of_injective _ σ.injective]
  simp only [old]

lemma Invariant.extend {t : ℝ} : ∀ {m v : ℕ} {F : (Fin (v + m) → ℕ) → ℝ}, Invariant F →
    Invariant (extend t m F)
  | 0, _, _, h => h
  | m + 1, _, F, h => Invariant.extend (m := m) (F := UnionWeight.step t F) (h.step t)

/-! ### The average over `k` colours -/

/-- The average of `F` over all choices of `v` colours from `k`. -/
noncomputable def average (k v : ℕ) (F : (Fin v → ℕ) → ℝ) : ℝ :=
  (1 / k) ^ v * ∑ d : Fin v → Fin k, F fun i ↦ d i

lemma step_eq_average {k : ℕ} (hk : 0 < k) {F : (Fin (v + 1) → ℕ) → ℝ} (h : Invariant F)
    {c : Fin v → ℕ} (hc : ∀ i, c i < k) :
    step (1 / k) F c = 1 / k * ∑ d : Fin k, F (snoc c d) := by
  have sub : univ.image c ⊆ range k := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := mem_image.mp hd
    exact mem_range.mpr (hc i)
  have card : #(univ.image c) ≤ k := (card_le_card sub).trans_eq (card_range k)
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [Fin.sum_univ_eq_sum_range (fun d ↦ F (snoc c d)) k, ← sum_sdiff sub,
    sum_congr rfl fun d hd ↦ h.eq_of_notMem (mem_sdiff.mp hd).2 (fresh_notMem c), sum_const,
    card_sdiff_of_subset sub, card_range, nsmul_eq_mul, Nat.cast_sub card, step]
  field_simp
  ring

/-- **For `t = 1 / k` the expectation is the average over `k` colours.** -/
lemma extend_eq_average {k : ℕ} (hk : 0 < k) : ∀ {m v : ℕ} {F : (Fin (v + m) → ℕ) → ℝ},
    Invariant F → ∀ {c : Fin v → ℕ}, (∀ i, c i < k) →
      extend (1 / k) m F c = average k m fun d ↦ F (Fin.append c d)
  | 0, v, F, _, c, _ => by
    have (d : Fin 0 → ℕ) : Fin.append c d = c := by
      rw [Subsingleton.elim d Fin.elim0, Fin.append_elim0]
      rfl
    simp [average, extend, this]
  | m + 1, v, F, h, c, hc => by
    have bound (d : Fin m → Fin k) (i : Fin (v + m)) : Fin.append c (fun i ↦ (d i : ℕ)) i < k := by
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
      · rw [Fin.append_left]; exact hc i
      · rw [Fin.append_right]; exact (d i).2
    have join (d : Fin m → Fin k) (e : Fin k) :
        Fin.append c (fun i ↦ ((Fin.snoc (α := fun _ ↦ Fin k) d e : Fin (m + 1) → Fin k) i : ℕ)) =
          snoc (Fin.append c fun i ↦ (d i : ℕ)) e := by
      refine Eq.trans ?_ (Fin.append_snoc c (fun i ↦ (d i : ℕ)) (e : ℕ))
      congr 1
      exact Fin.comp_snoc (fun a : Fin k ↦ (a : ℕ)) d e
    rw [extend, extend_eq_average hk (h.step _) hc, average, average,
      sum_congr rfl fun d _ ↦ step_eq_average hk h (bound d), ← mul_sum, ← mul_assoc, ← pow_succ,
      ← (Fin.snocEquiv fun _ : Fin (m + 1) ↦ Fin k).sum_comp, Fintype.sum_prod_type, sum_comm]
    congr 1
    exact sum_congr rfl fun e _ ↦ sum_congr rfl fun d _ ↦ (congrArg F (join d e)).symm

/-! ### Signs -/

lemma step_nonneg {t : ℝ} (ht : 0 ≤ t) (hv : ∀ j ≤ v, j * t ≤ 1) {F : (Fin (v + 1) → ℕ) → ℝ}
    (hF : ∀ c, 0 ≤ F c) (c : Fin v → ℕ) : 0 ≤ step t F c :=
  add_nonneg (mul_nonneg ht (sum_nonneg fun _ _ ↦ hF _))
    (mul_nonneg (sub_nonneg.mpr (hv _ (card_image_le.trans_eq (by simp)))) (hF _))

/-- The expectation is not negative while the probabilities of new colours are not negative. -/
lemma extend_nonneg {t : ℝ} (ht : 0 ≤ t) : ∀ {m v : ℕ}, (∀ j < v + m, j * t ≤ 1) →
    ∀ {F : (Fin (v + m) → ℕ) → ℝ}, (∀ c, 0 ≤ F c) → ∀ c, 0 ≤ extend t m F c
  | 0, _, _, _, hF, c => hF c
  | m + 1, v, h, _, hF, c =>
    extend_nonneg ht (fun j hj ↦ h j (by omega)) (step_nonneg ht (fun j hj ↦ h j (by omega)) hF) c

/-! ### Polynomials -/

/-- The function is a polynomial. -/
def IsPoly (f : ℝ → ℝ) : Prop := ∃ P : Polynomial ℝ, ∀ t, f t = P.eval t

namespace IsPoly

lemma const (a : ℝ) : IsPoly fun _ ↦ a := ⟨.C a, by simp⟩

lemma id : IsPoly fun t ↦ t := ⟨.X, by simp⟩

lemma add {f g : ℝ → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun t ↦ f t + g t := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, by simp [hP, hQ]⟩

lemma sub {f g : ℝ → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun t ↦ f t - g t := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P - Q, by simp [hP, hQ]⟩

lemma mul {f g : ℝ → ℝ} (hf : IsPoly f) (hg : IsPoly g) : IsPoly fun t ↦ f t * g t := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, by simp [hP, hQ]⟩

lemma sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i, IsPoly (f i)) :
    IsPoly fun t ↦ ∑ i ∈ s, f i t := by
  choose P hP using h
  exact ⟨∑ i ∈ s, P i, by simp [hP, Polynomial.eval_finsetSum]⟩

lemma prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i, IsPoly (f i)) :
    IsPoly fun t ↦ ∏ i ∈ s, f i t := by
  choose P hP using h
  exact ⟨∏ i ∈ s, P i, by simp [hP, Polynomial.eval_prod]⟩

/-- A polynomial with the zeros `1 / k` is zero. -/
lemma eq_zero {f : ℝ → ℝ} (hf : IsPoly f) (h : ∀ k : ℕ, 0 < k → f (1 / k) = 0) (t : ℝ) :
    f t = 0 := by
  obtain ⟨P, hP⟩ := hf
  have : P = 0 := by
    refine P.eq_zero_of_infinite_isRoot
      (Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (1 / (k + 1 : ℕ) : ℝ)) ?_ fun k ↦ ?_)
    · intro a b hab
      simpa using hab
    · exact (hP _).symm.trans (h (k + 1) k.succ_pos)
  rw [hP, this, Polynomial.eval_zero]

lemma step {F : ℝ → (Fin (v + 1) → ℕ) → ℝ} (h : ∀ c, IsPoly fun t ↦ F t c) (c : Fin v → ℕ) :
    IsPoly fun t ↦ step t (F t) c :=
  (id.mul (sum _ fun _ ↦ h _)).add (((const 1).sub ((const _).mul id)).mul (h _))

lemma extend : ∀ {m v : ℕ} {F : ℝ → (Fin (v + m) → ℕ) → ℝ}, (∀ c, IsPoly fun t ↦ F t c) →
    ∀ c, IsPoly fun t ↦ extend t m (F t) c
  | 0, _, _, h, c => h c
  | _ + 1, _, _, h, c => extend (step h) c

end IsPoly

/-! ### Starting without colours -/

/-- The expectation of `F` over `v` random colours. -/
noncomputable def run (t : ℝ) (v : ℕ) (F : (Fin v → ℕ) → ℝ) : ℝ :=
  extend t v (v := 0) (fun c ↦ F (c ∘ Fin.cast (Nat.zero_add v).symm)) Fin.elim0

lemma run_succ (t : ℝ) (F : (Fin (v + 1) → ℕ) → ℝ) : run t (v + 1) F = run t v (step t F) := by
  have cast {u w : ℕ} (h : w = u) (F : (Fin (w + 1) → ℕ) → ℝ) (c : Fin u → ℕ) :
      step t (fun c' ↦ F (c' ∘ Fin.cast (congrArg (· + 1) h))) c = step t F (c ∘ Fin.cast h) := by
    subst h
    rfl
  exact congrArg (extend t v (v := 0) · Fin.elim0) (funext (cast (Nat.zero_add v).symm F))

lemma run_eq_average {k : ℕ} (hk : 0 < k) {F : (Fin v → ℕ) → ℝ} (h : Invariant F) :
    run (1 / k) v F = average k v F := by
  rw [run, extend_eq_average hk (fun σ c ↦ h σ _) (fun i ↦ i.elim0), average, average]
  congr 1
  refine sum_congr rfl fun d _ ↦ congrArg F ?_
  rw [Fin.elim0_append]
  rfl

lemma run_nonneg {t : ℝ} (ht : 0 ≤ t) (hv : ∀ j < v, j * t ≤ 1) {F : (Fin v → ℕ) → ℝ}
    (hF : ∀ c, 0 ≤ F c) : 0 ≤ run t v F :=
  extend_nonneg ht (by simpa using hv) (fun _ ↦ hF _) _

lemma IsPoly.run {F : ℝ → (Fin v → ℕ) → ℝ} (h : ∀ c, IsPoly fun t ↦ F t c) :
    IsPoly fun t ↦ run t v (F t) :=
  IsPoly.extend (fun _ ↦ h _) _

end UnionWeight

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random labels in rows

For `n` rows of labels we draw labels `y p` independently for the places `p`. A place consists of a
part (`0`, `1` or `2`), a row and a position. The rows are permuted at random, and `mean` sums over
all permutations and all draws, so `mean 1 = n!`.

* `RowSystem.mean_comp`: the mean does not change if the places are permuted along the rows.
* `RowSystem.mean_first`: the mean of a function of one label from each row.
* `RowSystem.mean_slack_nonneg`: the mean of a nonnegative function with two factors `1 - 2 * m`,
  where `m` is the conflict load of a label, if all loads are at most `1 / 2`.
-/

@[expose] public section

open Finset

namespace ClearRows

/-- Rows of labels: the probabilities `prob r` of the labels in row `r`. The function `c` is `1` for
two labels in conflict and `0` otherwise. -/
structure RowSystem (n : ℕ) (V : Type*) [Fintype V] where
  prob : Fin n → V → ℝ
  prob_nonneg : ∀ r v, 0 ≤ prob r v
  sum_prob : ∀ r, ∑ v, prob r v = 1
  c : V → V → ℝ
  c_eq : ∀ u v, c u v = 0 ∨ c u v = 1
  c_symm : ∀ u v, c u v = c v u

/-- The places of one part: a row and a position. -/
abbrev Part (n : ℕ) := Fin n × Fin 2

/-- The places: a part, a row and a position. -/
abbrev Place (n : ℕ) := Fin 3 × Part n

namespace RowSystem

variable {n : ℕ} {V : Type*} [Fintype V] (G : RowSystem n V)

/-- All conflict loads are at most `1 / 2`. Conflicts inside a row do not count. -/
def Half : Prop :=
  ∀ r u, G.prob r u ≠ 0 → ∑ s, (if r = s then 0 else ∑ v, G.prob s v * G.c u v) ≤ 1 / 2

/-- The probability of the draw `y`, if the row `r` of the places is the row `π r`. -/
noncomputable def drawProb (π : Equiv.Perm (Fin n)) (y : Place n → V) : ℝ :=
  ∏ p, G.prob (π p.2.1) (y p)

/-- The sum of the expectations of `f` over all permutations of the rows. -/
noncomputable def mean (f : (Place n → V) → ℝ) : ℝ := ∑ π, ∑ y, G.drawProb π y * f y

lemma c_nonneg (u v : V) : 0 ≤ G.c u v := by rcases G.c_eq u v with h | h <;> simp [h]

lemma c_le_one (u v : V) : G.c u v ≤ 1 := by rcases G.c_eq u v with h | h <;> simp [h]

lemma mean_add (f g : (Place n → V) → ℝ) :
    G.mean (fun y ↦ f y + g y) = G.mean f + G.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

lemma mean_mul_left (a : ℝ) (f : (Place n → V) → ℝ) : G.mean (fun y ↦ a * f y) = a * G.mean f := by
  simp only [mean, mul_sum, mul_left_comm]

lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → (Place n → V) → ℝ) :
    G.mean (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, G.mean (f i) := by
  simp only [mean, mul_sum]
  exact (sum_congr rfl fun π _ ↦ sum_comm).trans sum_comm

lemma mean_nonneg {f : (Place n → V) → ℝ} (h : ∀ y, 0 ≤ f y) : 0 ≤ G.mean f :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    mul_nonneg (prod_nonneg fun _ _ ↦ G.prob_nonneg _ _) (h _)

lemma mean_comp (σ : Equiv.Perm (Place n)) (τ : Equiv.Perm (Fin n)) (h : ∀ p, (σ p).2.1 = τ p.2.1)
    (f : (Place n → V) → ℝ) : G.mean (fun y ↦ f (y ∘ σ)) = G.mean f := by
  unfold mean
  rw [← Equiv.sum_comp (Equiv.mulRight τ) fun π ↦ ∑ y, G.drawProb π y * f y]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [← (σ.arrowCongr (Equiv.refl V)).sum_comp (fun y ↦ G.drawProb π y * f (y ∘ σ))]
  refine sum_congr rfl fun y _ ↦ ?_
  congr 1
  · unfold drawProb
    rw [← Equiv.prod_comp σ]
    simp [h]
  · congr 1; ext p; simp

/-- Only the first places of the rows matter. -/
lemma sum_drawProb_first (π : Equiv.Perm (Fin n)) (g : (Fin n → V) → ℝ) :
    ∑ y, G.drawProb π y * g (fun r ↦ y (0, r, 0)) = ∑ z, (∏ r, G.prob (π r) (z r)) * g z := by
  classical
  rw [← sum_fiberwise univ (fun (y : Place n → V) (r : Fin n) ↦ y (0, r, 0))]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [sum_congr rfl fun y hy ↦ by rw [(mem_filter.mp hy).2], ← sum_mul]
  congr 1
  have : (univ.filter fun y : Place n → V ↦ (fun r ↦ y (0, r, 0)) = z) =
      Fintype.piFinset fun p ↦ if p.1 = 0 ∧ p.2.2 = 0 then {z p.2.1} else univ := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    refine ⟨fun h p ↦ ?_, fun h r ↦ by simpa using h (0, r, 0)⟩
    split_ifs with hp
    · obtain ⟨s, r, i⟩ := p
      obtain ⟨rfl, rfl⟩ := hp
      simpa using h r
    · exact mem_univ _
  rw [this]
  unfold drawProb
  rw [← prod_univ_sum (fun p : Place n ↦ if p.1 = 0 ∧ p.2.2 = 0 then {z p.2.1} else univ)
    (fun p v ↦ G.prob (π p.2.1) v)]
  simp [Fintype.prod_prod_type, Fin.prod_univ_three, Fin.prod_univ_two, sum_prob]

/-- The mean of a function of the first places that does not depend on their order. -/
lemma mean_first (g : (Fin n → V) → ℝ) (hg : ∀ z (π : Equiv.Perm (Fin n)), g (z ∘ π) = g z) :
    G.mean (fun y ↦ g fun r ↦ y (0, r, 0)) = n.factorial * ∑ z, (∏ r, G.prob r (z r)) * g z := by
  have (π : Equiv.Perm (Fin n)) : ∑ z, (∏ r, G.prob (π r) (z r)) * g z =
      ∑ z, (∏ r, G.prob r (z r)) * g z := by
    rw [← (π.symm.arrowCongr (Equiv.refl V)).sum_comp]
    refine sum_congr rfl fun z _ ↦ ?_
    have e : (π.symm.arrowCongr (Equiv.refl V)) z = z ∘ π := by ext; simp
    rw [e, hg, ← Equiv.prod_comp π fun r ↦ G.prob r (z r)]
    rfl
  simp only [mean, sum_drawProb_first, this, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

/-! ### The three parts of a draw -/

/-- The probability of the labels in one part. -/
noncomputable def partProb (π : Equiv.Perm (Fin n)) (a : Part n → V) : ℝ :=
  ∏ q, G.prob (π q.1) (a q)

omit [Fintype V] in
/-- The draw with the given parts. -/
def _root_.ClearRows.join (a b c : Part n → V) : Place n → V := fun p ↦ ![a, b, c] p.1 p.2

lemma partProb_nonneg (π : Equiv.Perm (Fin n)) (a : Part n → V) : 0 ≤ G.partProb π a :=
  prod_nonneg fun _ _ ↦ G.prob_nonneg _ _

lemma sum_drawProb (π : Equiv.Perm (Fin n)) (f : (Place n → V) → ℝ) :
    ∑ y, G.drawProb π y * f y = ∑ a, ∑ b, ∑ c,
      G.partProb π a * (G.partProb π b * (G.partProb π c * f (join a b c))) := by
  let e : ((Part n → V) × (Part n → V) × (Part n → V)) ≃ (Place n → V) :=
    { toFun := fun t ↦ join t.1 t.2.1 t.2.2
      invFun := fun y ↦ (fun q ↦ y (0, q), fun q ↦ y (1, q), fun q ↦ y (2, q))
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by ext ⟨s, q⟩; fin_cases s <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
  have : G.drawProb π (join a b c) = G.partProb π a * G.partProb π b * G.partProb π c := by
    unfold drawProb
    rw [Fintype.prod_prod_type, Fin.prod_univ_three]
    rfl
  change G.drawProb π (join a b c) * f (join a b c) = _
  rw [this]
  ring

/-- The factor `1 - 2 * m` for the label `u` of the row `ρ`, with the load `m` replaced by the
conflicts with one label from each row. -/
def slack (ρ : Option (Fin n × V)) (z : Fin n → V) : ℝ :=
  ρ.elim 1 fun q ↦ 1 - 2 * ∑ r, if r = q.1 then 0 else G.c q.2 (z r)

lemma sum_slack_nonneg (half : G.Half) (π : Equiv.Perm (Fin n)) (ρ : Option (Fin n × V))
    (h : ∀ q ∈ ρ, G.prob (π q.1) q.2 ≠ 0) :
    0 ≤ ∑ z : Fin n → V, (∏ r, G.prob (π r) (z r)) * G.slack ρ z := by
  classical
  rcases ρ with _ | ⟨ρ, u⟩
  · exact sum_nonneg fun z _ ↦ mul_nonneg (prod_nonneg fun _ _ ↦ G.prob_nonneg _ _) zero_le_one
  have total : ∑ z : Fin n → V, ∏ r, G.prob (π r) (z r) = 1 := by
    have h := prod_univ_sum (fun _ : Fin n ↦ (univ : Finset V)) fun r v ↦ G.prob (π r) v
    simp only [sum_prob, prod_const_one, Fintype.piFinset_univ] at h
    exact h.symm
  have one (r : Fin n) : ∑ z : Fin n → V, (∏ r, G.prob (π r) (z r)) * G.c u (z r) =
      ∑ v, G.prob (π r) v * G.c u v := by
    have h := prod_univ_sum (fun _ : Fin n ↦ (univ : Finset V)) fun k v ↦
      G.prob (π k) v * if k = r then G.c u v else 1
    rw [Fintype.piFinset_univ, prod_eq_single r (fun k _ hk ↦ by simp [hk, sum_prob])
      (by simp)] at h
    simp only [ite_true, prod_mul_distrib, prod_ite_eq', mem_univ] at h
    exact h.symm
  have key : ∑ z : Fin n → V, (∏ r, G.prob (π r) (z r)) * G.slack (some (ρ, u)) z =
      1 - 2 * ∑ s, if π ρ = s then 0 else ∑ v, G.prob s v * G.c u v := by
    rw [← Equiv.sum_comp π]
    simp only [slack, Option.elim_some, mul_sub, mul_one, sum_sub_distrib, total,
      mul_left_comm _ (2 : ℝ), ← mul_sum, π.injective.eq_iff, @eq_comm _ ρ]
    congr 2
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ ↦ ?_
    split_ifs
    · simp
    · exact one r
  rw [key]
  linarith [half (π ρ) u (h _ rfl)]

/-- The label in a place, together with its row. -/
def label (y : Place n → V) (p : Option (Place n)) : Option (Fin n × V) :=
  p.map fun a ↦ (a.2.1, y a)

/-- **The terms with slack factors.** -/
theorem mean_slack_nonneg (half : G.Half) {f : (Place n → V) → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hf' : ∀ a b c c', f (join a b c) = f (join a b c')) {p q : Option (Place n)}
    (hp : ∀ a ∈ p, a.1 ≠ 2) (hq : ∀ a ∈ q, a.1 ≠ 2) :
    0 ≤ G.mean fun y ↦ f y * (G.slack (label y p) (fun r ↦ y (2, r, 0)) *
      G.slack (label y q) (fun r ↦ y (2, r, 1))) := by
  classical
  refine sum_nonneg fun π _ ↦ ?_
  rw [sum_drawProb]
  refine sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ ?_
  simp only [← mul_sum]
  by_cases ha : G.partProb π a = 0
  · simp [ha]
  by_cases hb : G.partProb π b = 0
  · simp [hb]
  refine mul_nonneg (G.partProb_nonneg π a) (mul_nonneg (G.partProb_nonneg π b) ?_)
  have lab {p : Option (Place n)} (hp : ∀ a ∈ p, a.1 ≠ 2) (c : Part n → V) :
      label (join a b c) p = label (join a b b) p := by
    rcases p with _ | ⟨s, r⟩
    · rfl
    · have := hp _ rfl
      fin_cases s <;> first | rfl | exact absurd rfl this
  have pos {p : Option (Place n)} (hp : ∀ a ∈ p, a.1 ≠ 2) :
      ∀ q ∈ label (join a b b) p, G.prob (π q.1) q.2 ≠ 0 := by
    rcases p with _ | ⟨s, r⟩
    · simp [label]
    · rintro _ ⟨rfl⟩
      have := hp _ rfl
      fin_cases s
      · exact prod_ne_zero_iff.mp ha r (mem_univ r)
      · exact prod_ne_zero_iff.mp hb r (mem_univ r)
      · exact absurd rfl this
  let e : ((Fin n → V) × (Fin n → V)) ≃ (Part n → V) :=
    { toFun := fun t q ↦ ![t.1, t.2] q.2 q.1
      invFun := fun c ↦ (fun r ↦ c (r, 0), fun r ↦ c (r, 1))
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ by ext ⟨r, i⟩; fin_cases i <;> rfl }
  have split : ∑ c, G.partProb π c * (f (join a b c) *
      (G.slack (label (join a b c) p) (fun r ↦ join a b c (2, r, 0)) *
        G.slack (label (join a b c) q) (fun r ↦ join a b c (2, r, 1)))) =
      f (join a b b) * ((∑ z, (∏ r, G.prob (π r) (z r)) * G.slack (label (join a b b) p) z) *
        ∑ z, (∏ r, G.prob (π r) (z r)) * G.slack (label (join a b b) q) z) := by
    rw [← e.sum_comp, Fintype.sum_prod_type, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun z' _ ↦ ?_
    have hprob : G.partProb π (e (z, z')) =
        (∏ r, G.prob (π r) (z r)) * ∏ r, G.prob (π r) (z' r) := by
      simp only [partProb, Fintype.prod_prod_type, Fin.prod_univ_two, prod_mul_distrib]
      rfl
    rw [hprob, lab hp, lab hq, hf' a b _ b]
    change _ * (_ * (G.slack _ z * G.slack _ z')) = _
    ring
  rw [split]
  exact mul_nonneg (hf _) (mul_nonneg (G.sum_slack_nonneg half π _ (pos hp))
    (G.sum_slack_nonneg half π _ (pos hq)))

end RowSystem

end ClearRows

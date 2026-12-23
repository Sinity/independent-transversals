module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random rows and random labels

The names `0, …, K - 1` get different rows at random, and for each place, that is a copy and a
name, a label of this row is drawn. All labels are independent.

* `System.mean_comp`: the mean does not change if the places are permuted along the names.
* `sum_new`: a sum over all rows without a name below `r` can be taken over the row with the name
  `r`, if the summand depends on the names below `r` only.
* `System.label_first`: the labels of the copy `0` can be taken from one label in each row.
* `System.mean_mass`: the mean of a product with the conflict mass of a label.
-/

@[expose] public section

open Finset Function

namespace ClearSets.FourRows

/-- Rows of labels: the probabilities `prob i` of the labels in row `i`. The function `c` is `1` for
two labels in conflict and `0` otherwise. -/
structure System (I V : Type*) [Fintype V] where
  prob : I → V → ℝ
  prob_nonneg : ∀ i v, 0 ≤ prob i v
  sum_prob : ∀ i, ∑ v, prob i v = 1
  c : V → V → ℝ
  c_eq : ∀ u v, c u v = 0 ∨ c u v = 1
  c_symm : ∀ u v, c u v = c v u
  c_self : ∀ u, c u u = 0

/-- The places: a copy and the name of a row. -/
abbrev Place (K : ℕ) := Fin 6 × Fin K

/-! ### Products of distributions -/

section Product

variable {P V : Type*} [Fintype P] [DecidableEq P] [Fintype V]

/-- The mean of a function of independent labels. -/
def expect (w : P → V → ℝ) (f : (P → V) → ℝ) : ℝ := ∑ y : P → V, (∏ p, w p (y p)) * f y

variable {w w' : P → V → ℝ}

lemma sum_prod_eq_one (w1 : ∀ p, ∑ v, w p v = 1) : ∑ y : P → V, ∏ p, w p (y p) = 1 := by
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]
  simp [w1]

/-- The mean depends only on the distributions of the labels that occur in the function. -/
lemma expect_congr (w1 : ∀ p, ∑ v, w p v = 1) (w1' : ∀ p, ∑ v, w' p v = 1) (S : Finset P)
    (hw : ∀ p ∈ S, w p = w' p) {f : (P → V) → ℝ}
    (hf : ∀ y z, (∀ p ∈ S, y p = z p) → f y = f z) : expect w f = expect w' f := by
  let σ (y : (P → V) × (P → V)) : (P → V) × (P → V) := (S.piecewise y.1 y.2, S.piecewise y.2 y.1)
  have inv : Involutive σ := fun y ↦ by
    refine Prod.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_) <;> by_cases h : p ∈ S <;> simp [σ, h]
  have hσ (y : (P → V) × (P → V)) : (∏ p, w' p ((σ y).1 p)) * ∏ p, w p ((σ y).2 p) =
      (∏ p, w p (y.1 p)) * ∏ p, w' p (y.2 p) := by
    simp only [← prod_mul_distrib]
    refine prod_congr rfl fun p _ ↦ ?_
    by_cases h : p ∈ S <;> simp [σ, h, hw, mul_comm]
  have h1 : expect w f = ∑ y : (P → V) × (P → V),
      (∏ p, w p (y.1 p)) * (∏ p, w' p (y.2 p)) * f y.1 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ ↦ ?_
    dsimp only
    rw [← sum_mul, ← mul_sum, sum_prod_eq_one w1', mul_one]
  have h2 : expect w' f = ∑ y : (P → V) × (P → V),
      (∏ p, w' p (y.1 p)) * (∏ p, w p (y.2 p)) * f y.1 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ ↦ ?_
    dsimp only
    rw [← sum_mul, ← mul_sum, sum_prod_eq_one w1, mul_one]
  rw [h1, h2]
  refine Eq.trans ?_ (Equiv.sum_comp (inv.toPerm _) _)
  refine sum_congr rfl fun y _ ↦ ?_
  change _ = (∏ p, w' p ((σ y).1 p)) * (∏ p, w p ((σ y).2 p)) * f (σ y).1
  rw [hσ, hf (σ y).1 y.1 fun p hp ↦ by simp [σ, hp]]

/-- One label may be drawn again. -/
lemma expect_update (w1 : ∀ p, ∑ v, w p v = 1) (p : P) (f : (P → V) → ℝ) :
    expect w f = expect w fun y ↦ ∑ v, w p v * f (update y p v) := by
  have swap (y : P → V) (v : V) :
      (∏ q, w q (update y p v q)) * w p (y p) = (∏ q, w q (y q)) * w p v := by
    have h : ∏ q ∈ univ.erase p, w q (update y p v q) = ∏ q ∈ univ.erase p, w q (y q) :=
      prod_congr rfl fun q hq ↦ by rw [update_of_ne (ne_of_mem_erase hq)]
    rw [← mul_prod_erase univ _ (mem_univ p), ← mul_prod_erase univ _ (mem_univ p), h, update_self]
    ring
  have h1 : expect w f = ∑ z : (P → V) × V, (∏ q, w q (z.1 q)) * w p z.2 * f z.1 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ ↦ ?_
    dsimp only
    rw [← sum_mul, ← mul_sum, w1, mul_one]
  have h2 : (expect w fun y ↦ ∑ v, w p v * f (update y p v)) =
      ∑ z : (P → V) × V, (∏ q, w q (z.1 q)) * w p z.2 * f (update z.1 p z.2) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ ↦ by ring
  have inv : Involutive fun z : (P → V) × V ↦ (update z.1 p z.2, z.1 p) := fun z ↦ by simp
  rw [h1, h2, ← Equiv.sum_comp (inv.toPerm _)]
  exact sum_congr rfl fun z _ ↦ by simp [swap]

end Product

/-! ### A new name -/

section New

variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ}

/-- The rows without a name below `r`. -/
def rest (r : ℕ) (f : Fin K ↪ I) : Finset I := ((univ.filter fun a : Fin K ↦ (a : ℕ) < r).map f)ᶜ

lemma mem_rest {r : ℕ} {f : Fin K ↪ I} {i : I} :
    i ∈ rest r f ↔ ∀ a : Fin K, (a : ℕ) < r → f a ≠ i := by
  simp [rest]

lemma card_rest {r : ℕ} (hr : r ≤ K) (f : Fin K ↪ I) : (#(rest r f) : ℝ) = Fintype.card I - r := by
  have h : #(univ.filter fun a : Fin K ↦ (a : ℕ) < r) = r := by
    rw [Fin.card_filter_val_lt, min_eq_right hr]
  have h1 : r ≤ Fintype.card I := by
    rw [← h, ← card_map f]
    exact card_le_univ _
  rw [rest, compl_eq_univ_sdiff, card_sdiff_of_subset (subset_univ _), card_map, h, card_univ,
    Nat.cast_sub h1]

lemma rest_eq_empty {r : ℕ} (hr : r = K ∧ Fintype.card I = K) {f : Fin K ↪ I} : rest r f = ∅ := by
  have := card_rest hr.1.le f
  rwa [hr.2, show (K : ℝ) = r by rw [hr.1], sub_self, Nat.cast_eq_zero, card_eq_zero] at this

/-- **A new name.** -/
theorem sum_new {r : ℕ} (hr : r < K) (g : (Fin K ↪ I) → I → ℝ)
    (hg : ∀ f f' : Fin K ↪ I, (∀ a : Fin K, (a : ℕ) < r → f a = f' a) → g f = g f') :
    ∑ f, ∑ i ∈ rest r f, g f i = (Fintype.card I - r) * ∑ f : Fin K ↪ I, g f (f ⟨r, hr⟩) := by
  let σ (z : (Fin K ↪ I) × I) : (Fin K ↪ I) × I :=
    (z.1.trans (Equiv.swap (z.1 ⟨r, hr⟩) z.2).toEmbedding, z.1 ⟨r, hr⟩)
  have old {z : (Fin K ↪ I) × I} (hz : z.2 ∈ rest r z.1) (a : Fin K) (ha : (a : ℕ) < r) :
      (σ z).1 a = z.1 a :=
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha.ne (congrArg Fin.val (z.1.injective h)))
      (mem_rest.mp hz a ha)
  have new (z : (Fin K ↪ I) × I) : (σ z).1 ⟨r, hr⟩ = z.2 := Equiv.swap_apply_left _ _
  have h1 : ∑ f, ∑ i ∈ rest r f, g f i =
      ∑ z ∈ univ.filter (fun z : (Fin K ↪ I) × I ↦ z.2 ∈ rest r z.1), g z.1 z.2 := by
    rw [sum_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun f _ ↦ by rw [← sum_filter]; simp
  have h2 : ∑ f : Fin K ↪ I, ∑ _i ∈ rest r f, g f (f ⟨r, hr⟩) =
      ∑ z ∈ univ.filter (fun z : (Fin K ↪ I) × I ↦ z.2 ∈ rest r z.1), g z.1 (z.1 ⟨r, hr⟩) := by
    rw [sum_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun f _ ↦ by rw [← sum_filter]; simp
  have h3 (z : (Fin K ↪ I) × I) (hz : z.2 ∈ rest r z.1) : (σ z).2 ∈ rest r (σ z).1 :=
    mem_rest.mpr fun a ha h ↦
      ha.ne (congrArg Fin.val (z.1.injective ((old hz a ha).symm.trans h)))
  have h4 (z : (Fin K ↪ I) × I) : σ (σ z) = z := by
    refine Prod.ext (Embedding.ext fun a ↦ ?_) (new z)
    change Equiv.swap ((σ z).1 ⟨r, hr⟩) (z.1 ⟨r, hr⟩) (Equiv.swap (z.1 ⟨r, hr⟩) z.2 (z.1 a)) = z.1 a
    rw [new, Equiv.swap_comm, Equiv.swap_apply_self]
  have h5 : ∑ f : Fin K ↪ I, ∑ _i ∈ rest r f, g f (f ⟨r, hr⟩) =
      (Fintype.card I - r) * ∑ f : Fin K ↪ I, g f (f ⟨r, hr⟩) := by
    rw [mul_sum]
    exact sum_congr rfl fun f _ ↦ by rw [sum_const, nsmul_eq_mul, card_rest hr.le]
  rw [← h5, h1, h2]
  refine sum_nbij' σ σ (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z _ ↦ h4 z) (fun z _ ↦ h4 z)
    fun z hz ↦ ?_
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact h3 z hz
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact h3 z hz
  · rw [mem_filter] at hz
    rw [new, hg _ _ (old hz.2)]

/-- A sum over all rows, split into the rows with a name below `r` and the others. -/
lemma sum_split {r : ℕ} (f : Fin K ↪ I) (g : I → ℝ) :
    ∑ i, g i = ∑ a ∈ univ.filter (fun a : Fin K ↦ (a : ℕ) < r), g (f a) + ∑ i ∈ rest r f, g i := by
  rw [← sum_map _ f g, rest]
  exact (sum_add_sum_compl _ _).symm

end New

/-! ### Some of the labels -/

section Marginal

variable {A P V : Type*} [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P] [Fintype V]

/-- The mean of a function of the labels in some places. -/
lemma expect_comp {w : P → V → ℝ} (w1 : ∀ p, ∑ v, w p v = 1) (e : A ↪ P) (g : (A → V) → ℝ) :
    expect w (fun y ↦ g (y ∘ e)) = expect (fun a ↦ w (e a)) g := by
  classical
  unfold expect
  rw [← sum_fiberwise univ fun (y : P → V) ↦ y ∘ e]
  refine sum_congr rfl fun z _ ↦ ?_
  have h (y : P → V) (hy : y ∈ univ.filter fun y : P → V ↦ y ∘ e = z) :
      (∏ p, w p (y p)) * g (y ∘ e) = (∏ p, w p (y p)) * g z := by rw [(mem_filter.mp hy).2]
  rw [sum_congr rfl h, ← sum_mul]
  congr 1
  have : (univ.filter fun y : P → V ↦ y ∘ e = z) =
      Fintype.piFinset fun p ↦ univ.filter fun v ↦ ∀ a, e a = p → v = z a := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff, comp_apply]
    exact ⟨fun h p a ha ↦ ha ▸ h a, fun h a ↦ h _ a rfl⟩
  rw [this, ← prod_univ_sum _ w, ← prod_subset (subset_univ (univ.map e)) fun p _ hp ↦ ?_, prod_map]
  · refine prod_congr rfl fun a _ ↦ ?_
    simp only [e.injective.eq_iff, forall_eq]
    rw [sum_filter, sum_eq_single (z a)] <;> simp +contextual
  · simp only [mem_map, mem_univ, true_and, not_exists] at hp
    simp [hp, w1]

end Marginal

/-! ### The mean -/

namespace System

variable {I V : Type*} [Fintype V] (S : System I V) {K : ℕ}

/-- The mean over the labels in all places, if the names have the rows `f`. -/
def label (f : Fin K ↪ I) (F : (Place K → V) → ℝ) : ℝ :=
  expect (fun p : Place K ↦ S.prob (f p.2)) F

/-- The sum over all choices `f` of the rows for the names, of the mean over the labels. -/
noncomputable def mean [Fintype I] (F : (Fin K ↪ I) → (Place K → V) → ℝ) : ℝ := by
  classical exact ∑ f : Fin K ↪ I, S.label f (F f)

lemma label_add (f : Fin K ↪ I) (F F' : (Place K → V) → ℝ) :
    S.label f (fun y ↦ F y + F' y) = S.label f F + S.label f F' := by
  simp only [label, expect, mul_add, sum_add_distrib]

lemma label_mul_left (f : Fin K ↪ I) (a : ℝ) (F : (Place K → V) → ℝ) :
    S.label f (fun y ↦ a * F y) = a * S.label f F := by
  simp only [label, expect, mul_sum, mul_left_comm]

lemma label_sum {ι : Type*} (s : Finset ι) (f : Fin K ↪ I) (F : ι → (Place K → V) → ℝ) :
    S.label f (fun y ↦ ∑ k ∈ s, F k y) = ∑ k ∈ s, S.label f (F k) := by
  simp only [label, expect, mul_sum]
  exact sum_comm

variable [Fintype I]

lemma mean_mul_left (a : ℝ) (F : (Fin K ↪ I) → (Place K → V) → ℝ) :
    S.mean (fun f y ↦ a * F f y) = a * S.mean F := by
  simp only [mean, label_mul_left, mul_sum]

lemma mean_add (F F' : (Fin K ↪ I) → (Place K → V) → ℝ) :
    S.mean (fun f y ↦ F f y + F' f y) = S.mean F + S.mean F' := by
  simp only [mean, label_add, sum_add_distrib]

lemma mean_sum {ι : Type*} (s : Finset ι) (F : ι → (Fin K ↪ I) → (Place K → V) → ℝ) :
    S.mean (fun f y ↦ ∑ k ∈ s, F k f y) = ∑ k ∈ s, S.mean (F k) := by
  simp only [mean, label_sum]
  exact sum_comm

/-- The places may be permuted along a permutation of the names. -/
lemma mean_comp (σ : Equiv.Perm (Place K)) (τ : Equiv.Perm (Fin K)) (h : ∀ p, (σ p).2 = τ p.2)
    (Φ : (Place K → V) → ℝ) : S.mean (fun _ y ↦ Φ (y ∘ σ)) = S.mean fun _ y ↦ Φ y := by
  classical
  let T : (Fin K ↪ I) ≃ (Fin K ↪ I) :=
    { toFun := fun f ↦ τ.symm.toEmbedding.trans f
      invFun := fun f ↦ τ.toEmbedding.trans f
      left_inv := fun f ↦ by ext; simp
      right_inv := fun f ↦ by ext; simp }
  rw [mean, mean, ← T.sum_comp]
  refine sum_congr rfl fun f _ ↦ ?_
  refine (expect_comp (w := fun p : Place K ↦ S.prob (T f p.2)) (fun p ↦ S.sum_prob _)
    σ.toEmbedding Φ).trans ?_
  simp [label, T, h]

variable [DecidableEq I]

/-- The labels of the copy `0` can be taken from one choice of labels in all rows. -/
lemma label_first (f : Fin K ↪ I) (Φ : (Fin K → V) → ℝ) :
    S.label f (fun y ↦ Φ fun a ↦ y (0, a)) = expect S.prob fun x ↦ Φ (x ∘ f) := by
  rw [expect_comp S.sum_prob f Φ]
  exact expect_comp (w := fun p : Place K ↦ S.prob (f p.2)) (fun p ↦ S.sum_prob _)
    ⟨fun a ↦ (0, a), fun a b h ↦ congrArg Prod.snd h⟩ Φ

/-- The conflict mass of the label `u`, without the row `i`. -/
def mass (i : I) (u : V) : ℝ := ∑ j ∈ univ.erase i, ∑ v, S.prob j v * S.c u v

/-- **The conflict mass of a label.** The function `F` depends only on the names below `r` and not
on the labels of the copy `k`. -/
theorem mean_mass {r : ℕ} (hr : r < K ∨ r = K ∧ Fintype.card I = K) {k : Fin 6} {a : Place K}
    (ha : (a.2 : ℕ) < r) (hk : a.1 ≠ k)
    {F : (Fin K ↪ I) → (Place K → V) → ℝ}
    (hF : ∀ f f' y y', (∀ b : Fin K, (b : ℕ) < r → f b = f' b) →
      (∀ p : Place K, (p.2 : ℕ) < r → p.1 ≠ k → y p = y' p) → F f y = F f' y') :
    S.mean (fun f y ↦ F f y * S.mass (f a.2) (y a)) =
      ∑ b ∈ univ.filter (fun b : Fin K ↦ (b : ℕ) < r ∧ b ≠ a.2),
        S.mean (fun f y ↦ F f y * S.c (y a) (y (k, b))) +
      (Fintype.card I - r) *
        if h : r < K then S.mean fun f y ↦ F f y * S.c (y a) (y (k, ⟨r, h⟩)) else 0 := by
  classical
  let g (f : Fin K ↪ I) (i : I) : ℝ :=
    S.label f fun y ↦ F f y * ∑ v, S.prob i v * S.c (y a) v
  have draw (f : Fin K ↪ I) (b : Fin K) :
      g f (f b) = S.label f fun y ↦ F f y * S.c (y a) (y (k, b)) := by
    unfold label
    rw [expect_update (fun p ↦ S.sum_prob _) (k, b)]
    refine congrArg (expect _) (funext fun y ↦ ?_)
    rw [mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [hF f f (update y (k, b) v) y (fun _ _ ↦ rfl) fun p _ hp ↦
      update_of_ne (fun h ↦ hp (congrArg Prod.fst h)) _ _,
      update_self, update_of_ne fun h ↦ hk (congrArg Prod.fst h)]
    ring
  have split (f : Fin K ↪ I) : (S.label f fun y ↦ F f y * S.mass (f a.2) (y a)) =
      ∑ b ∈ univ.filter (fun b : Fin K ↦ (b : ℕ) < r ∧ b ≠ a.2), g f (f b) +
        ∑ i ∈ rest r f, g f i := by
    have h1 : (S.label f fun y ↦ F f y * S.mass (f a.2) (y a)) =
        ∑ i ∈ univ.erase (f a.2), g f i := by
      simp only [mass, mul_sum (s := univ.erase _), label_sum, g]
    have h2 := sum_split (r := r) f fun i ↦ if i = f a.2 then 0 else g f i
    have h3 : ∑ i ∈ rest r f, (if i = f a.2 then 0 else g f i) = ∑ i ∈ rest r f, g f i :=
      sum_congr rfl fun i hi ↦ ite_eq_right fun h ↦ mem_rest.mp hi _ ha h.symm
    rw [h1, ← h3, ← filter_filter, sum_filter _ (s := univ.filter _), ← filter_ne',
      sum_filter]
    simpa only [f.injective.eq_iff, ite_not] using h2
  have local_ (f f' : Fin K ↪ I) (h : ∀ b : Fin K, (b : ℕ) < r → f b = f' b) : g f = g f' := by
    funext i
    have h1 : (fun y ↦ F f y * ∑ v, S.prob i v * S.c (y a) v) =
        fun y ↦ F f' y * ∑ v, S.prob i v * S.c (y a) v :=
      funext fun y ↦ by rw [hF f f' y y h fun _ _ _ ↦ rfl]
    simp only [g, h1]
    refine expect_congr (fun p ↦ S.sum_prob _) (fun p ↦ S.sum_prob _)
      (univ.filter fun p : Place K ↦ (p.2 : ℕ) < r)
      (fun p hp ↦ by rw [h _ (mem_filter.mp hp).2]) fun y z hyz ↦ ?_
    have hyz (p : Place K) (hp : (p.2 : ℕ) < r) : y p = z p :=
      hyz p (mem_filter.mpr ⟨mem_univ _, hp⟩)
    rw [hyz a ha, hF f' f' y z (fun _ _ ↦ rfl) fun p hp _ ↦ hyz p hp]
  simp only [mean, split, sum_add_distrib]
  rw [sum_comm]
  congr 1
  · exact sum_congr rfl fun b _ ↦ sum_congr rfl fun f _ ↦ draw f b
  · split_ifs with h
    · rw [sum_new h g local_]
      exact congrArg _ (sum_congr rfl fun f _ ↦ draw f _)
    · rw [mul_zero]
      exact sum_eq_zero fun f _ ↦ by rw [rest_eq_empty (hr.resolve_left h), sum_empty]

end System

end ClearSets.FourRows

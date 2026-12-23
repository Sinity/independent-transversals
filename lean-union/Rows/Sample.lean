module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random labels in rows

A conflict graph has labels `V` with weights, in `n` rows of total weight `1`. We draw
labels `y p` independently for the places `p`. A place consists of a part (`0`, `1` or `2`), a row
and a position. The rows are permuted at random, and `mean` sums over all permutations and all
draws, so `mean 1 = n!`.

* `ConflictGraph.mean_comp`: the mean does not change if the places are permuted along the rows.
* `ConflictGraph.mean_square`: a product of two expectations is a mean over two independent copies
  (parts `1` and `2`) of the labels that are integrated out.
* `ConflictGraph.mean_slack_eq`: the mean of the slack term, for every conflict graph.
* `ConflictGraph.mean_slack_nonneg`: it is not negative under the union condition
  `ConflictGraph.Union`: for two labels in conflict, the labels in conflict with one of them have
  total weight at most `1`.
-/

@[expose] public section

open Finset

namespace Rows

/-- Labels with weights in `n` rows of total weight `1`. The function `c` is `1` for two labels in
conflict and `0` otherwise. -/
structure ConflictGraph (n : ℕ) (V : Type*) [Fintype V] where
  row : V → Fin n
  weight : V → ℝ
  c : V → V → ℝ
  weight_nonneg : ∀ v, 0 ≤ weight v
  sum_row : ∀ r, ∑ v, (if row v = r then weight v else 0) = 1
  c_eq : ∀ u v, c u v = 0 ∨ c u v = 1
  c_symm : ∀ u v, c u v = c v u

/-- The places of one part: a row and a position. -/
abbrev Part (n : ℕ) := Fin n × Fin 2

/-- The places: a part, a row and a position. -/
abbrev Place (n : ℕ) := Fin 3 × Part n

lemma sum_swap {ι β γ : Type*} [Fintype β] [Fintype γ] (s : Finset ι) (f : ι → β → γ → ℝ) :
    ∑ i ∈ s, ∑ b, ∑ c, f i b c = ∑ b, ∑ c, ∑ i ∈ s, f i b c := by
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ sum_comm

namespace ConflictGraph

variable {n : ℕ} {V : Type*} [Fintype V] (G : ConflictGraph n V)

/-- The union condition: the neighbourhoods of two labels in conflict have weight at most `1`
together. -/
def Union : Prop :=
  ∀ u v, G.c u v = 1 → ∑ t, G.weight t * (G.c u t + G.c v t - G.c u t * G.c v t) ≤ 1

/-- The probability of `v` in row `r`. -/
noncomputable def prob (r : Fin n) (v : V) : ℝ := if G.row v = r then G.weight v else 0

/-- The probability of the draw `y`, if the row `r` of the places is the row `π r`. -/
noncomputable def drawProb (π : Equiv.Perm (Fin n)) (y : Place n → V) : ℝ :=
  ∏ p, G.prob (π p.2.1) (y p)

/-- The sum of the expectations of `f` over all permutations of the rows. -/
noncomputable def mean (f : (Place n → V) → ℝ) : ℝ := ∑ π, ∑ y, G.drawProb π y * f y

lemma c_nonneg (u v : V) : 0 ≤ G.c u v := by rcases G.c_eq u v with h | h <;> simp [h]

lemma c_le_one (u v : V) : G.c u v ≤ 1 := by rcases G.c_eq u v with h | h <;> simp [h]

lemma prob_nonneg (r : Fin n) (v : V) : 0 ≤ G.prob r v := by
  unfold prob; split_ifs; exacts [G.weight_nonneg v, le_rfl]

lemma sum_prob (r : Fin n) : ∑ v, G.prob r v = 1 := G.sum_row r

lemma sum_prob_perm (π : Equiv.Perm (Fin n)) (v : V) : ∑ r, G.prob (π r) v = G.weight v := by
  rw [Equiv.sum_comp π fun r ↦ G.prob r v]
  simp [prob]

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

/-! ### The three parts of a draw -/

/-- The probability of the labels in one part. -/
noncomputable def partProb (π : Equiv.Perm (Fin n)) (a : Part n → V) : ℝ :=
  ∏ q, G.prob (π q.1) (a q)

omit [Fintype V] in
/-- The draw with the given parts. -/
def _root_.Rows.join (a b c : Part n → V) : Place n → V := fun p ↦ ![a, b, c] p.1 p.2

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

/-- The expectation of a function of one label. -/
lemma sum_partProb_mul (π : Equiv.Perm (Fin n)) (q : Part n) (u : V → ℝ) :
    ∑ a, G.partProb π a * u (a q) = ∑ v, G.prob (π q.1) v * u v := by
  classical
  have h := prod_univ_sum (fun _ : Part n ↦ (univ : Finset V)) fun k v ↦
    G.prob (π k.1) v * if k = q then u v else 1
  rw [Fintype.piFinset_univ, prod_eq_single q (fun k _ hk ↦ by simp [hk, sum_prob])
    (by simp)] at h
  simp only [ite_true, prod_mul_distrib, prod_ite_eq', mem_univ] at h
  exact h.symm

lemma sum_partProb (π : Equiv.Perm (Fin n)) : ∑ a, G.partProb π a = 1 := by
  classical
  have h := prod_univ_sum (fun _ : Part n ↦ (univ : Finset V)) fun k v ↦ G.prob (π k.1) v
  simp only [sum_prob, prod_const_one, Fintype.piFinset_univ] at h
  exact h.symm

/-! ### Squares and the slack term -/

/-- Exchange the parts `1` and `2`. -/
def swapParts (p : Place n) : Place n := (![0, 2, 1] p.1, p.2)

omit [Fintype V] in
lemma join_comp_swapParts (a b c : Part n → V) : join a b c ∘ swapParts = join a c b := by
  ext ⟨s, q⟩; fin_cases s <;> rfl

/-- The expectation of `φ` over part `1`, given part `0`. -/
noncomputable def partMean (π : Equiv.Perm (Fin n)) (a : Part n → V) (φ : (Place n → V) → ℝ) : ℝ :=
  ∑ b, G.partProb π b * φ (join a b b)

/-- A quadratic form in expectations over part `1`, given part `0`. -/
lemma mean_square {m : ℕ} (M : ℕ → ℕ → ℝ) {w : (Place n → V) → ℝ}
    (hw : ∀ a b c, w (join a b c) = w (join a a a)) {φ : ℕ → (Place n → V) → ℝ}
    (hφ : ∀ i a b c, φ i (join a b c) = φ i (join a b b)) :
    G.mean (fun y ↦
      w y * ∑ i ∈ range m, ∑ j ∈ range (i + 1), M i j * (φ i y * φ j (y ∘ swapParts))) =
    ∑ π, ∑ a, G.partProb π a * (w (join a a a) * ∑ i ∈ range m, ∑ j ∈ range (i + 1),
      M i j * (G.partMean π a (φ i) * G.partMean π a (φ j))) := by
  refine sum_congr rfl fun π _ ↦ ?_
  rw [sum_drawProb]
  refine sum_congr rfl fun a _ ↦ ?_
  have step (i j : ℕ) : M i j * (G.partMean π a (φ i) * G.partMean π a (φ j)) =
      ∑ b, ∑ c, M i j *
        (G.partProb π b * φ i (join a b b) * (G.partProb π c * φ j (join a c c))) := by
    unfold partMean
    rw [sum_mul_sum, mul_sum]
    exact sum_congr rfl fun b _ ↦ mul_sum _ _ _
  have key : ∑ i ∈ range m, ∑ j ∈ range (i + 1),
      M i j * (G.partMean π a (φ i) * G.partMean π a (φ j)) =
      ∑ b, ∑ c, ∑ i ∈ range m, ∑ j ∈ range (i + 1), M i j *
        (G.partProb π b * φ i (join a b b) * (G.partProb π c * φ j (join a c c))) :=
    (sum_congr rfl fun i _ ↦ (sum_congr rfl fun j _ ↦ step i j).trans (sum_swap _ _)).trans
      (sum_swap _ _)
  rw [key, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [join_comp_swapParts, hw a b c]
  simp only [hφ _ a b c, hφ _ a c b, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

end ConflictGraph

/-- The weight of the labels in conflict with `x` or `z`, if `x` is in the row `π 0` and `z` in the
row `π 1`. A conflict inside a row is left out. -/
noncomputable def ConflictGraph.nearWeight {n : ℕ} {V : Type*} [Fintype V]
    (G : ConflictGraph (n + 2) V) (π : Equiv.Perm (Fin (n + 2))) (x z : V) : ℝ :=
  ∑ v, G.prob (π 0) v * G.c z v + ∑ v, G.prob (π 1) v * G.c x v +
    ∑ r : Fin n, ∑ v, G.prob (π r.succ.succ) v * (G.c x v + G.c z v - G.c x v * G.c z v)

/-- Two labels `x`, `x'` of one row in conflict with a label `z` of the next row, times the weight
that is missing to `1` in the union of the neighbourhoods of `x` and `z`. -/
lemma ConflictGraph.mean_slack_eq {n : ℕ} {V : Type*} [Fintype V] (G : ConflictGraph (n + 2) V) :
    (G.mean fun y ↦
      G.c (y (0, 0, 0)) (y (0, 1, 0)) * G.c (y (0, 0, 1)) (y (0, 1, 0)) *
        (1 - (G.c (y (0, 1, 0)) (y (1, 0, 0)) + G.c (y (0, 0, 0)) (y (1, 1, 0)) +
          ∑ r : Fin n, (G.c (y (0, 0, 0)) (y (1, r.succ.succ, 0)) +
            G.c (y (0, 1, 0)) (y (1, r.succ.succ, 0)) -
            G.c (y (0, 0, 0)) (y (1, r.succ.succ, 0)) *
              G.c (y (0, 1, 0)) (y (1, r.succ.succ, 0)))))) =
      ∑ π, ∑ a, G.partProb π a * (G.c (a (0, 0)) (a (1, 0)) * G.c (a (0, 1)) (a (1, 0)) *
        (1 - G.nearWeight π (a (0, 0)) (a (1, 0)))) := by
  refine sum_congr rfl fun π _ ↦ ?_
  rw [sum_drawProb]
  refine sum_congr rfl fun a _ ↦ ?_
  let x := a (0, 0)
  let z := a (1, 0)
  let u (t : V) : ℝ := G.c x t + G.c z t - G.c x t * G.c z t
  let K : ℝ := G.partProb π a * (G.c x z * G.c (a (0, 1)) z)
  have sum_eq : ∑ b, ∑ c, G.partProb π a * (G.partProb π b * (G.partProb π c *
      (G.c x z * G.c (a (0, 1)) z * (1 - (G.c z (b (0, 0)) + G.c x (b (1, 0)) +
        ∑ r : Fin n, u (b (r.succ.succ, 0))))))) = K * (1 - G.nearWeight π x z) := by
    have e : 1 - G.nearWeight π x z =
        ∑ b, G.partProb π b * (1 - (G.c z (b (0, 0)) + G.c x (b (1, 0)) +
          ∑ r : Fin n, u (b (r.succ.succ, 0)))) := by
      rw [nearWeight, ← G.sum_partProb_mul π (0, 0), ← G.sum_partProb_mul π (1, 0),
        sum_congr rfl fun r _ ↦ (G.sum_partProb_mul π (Fin.succ (Fin.succ r), 0) u).symm, sum_comm]
      simp only [mul_sub, mul_one, mul_add, mul_sum, sum_sub_distrib, sum_add_distrib,
        sum_partProb]
    have inner (p q X : ℝ) : ∑ c, p * (q * (G.partProb π c * X)) = p * (q * X) := by
      rw [← mul_sum, ← mul_sum, ← sum_mul, sum_partProb, one_mul]
    rw [e, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [inner]
    simp only [K]
    ring
  exact sum_eq.trans (mul_assoc _ _ _)

lemma ConflictGraph.nearWeight_le {n : ℕ} {V : Type*} [Fintype V] (G : ConflictGraph (n + 2) V)
    (π : Equiv.Perm (Fin (n + 2))) (x z : V) :
    G.nearWeight π x z ≤ ∑ t, G.weight t * (G.c x t + G.c z t - G.c x t * G.c z t) := by
  let u (t : V) : ℝ := G.c x t + G.c z t - G.c x t * G.c z t
  have hx t : G.c x t ≤ u t := by
    nlinarith [mul_nonneg (G.c_nonneg z t) (sub_nonneg.mpr (G.c_le_one x t))]
  have hz t : G.c z t ≤ u t := by
    nlinarith [mul_nonneg (G.c_nonneg x t) (sub_nonneg.mpr (G.c_le_one z t))]
  rw [nearWeight, sum_comm, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  rw [← G.sum_prob_perm π t, Fin.sum_univ_succ, Fin.sum_univ_succ, ← sum_mul]
  have h0 := mul_le_mul_of_nonneg_left (hz t) (G.prob_nonneg (π 0) t)
  have h1 := mul_le_mul_of_nonneg_left (hx t) (G.prob_nonneg (π 1) t)
  change _ ≤ _ * u t
  rw [Fin.succ_zero_eq_one]
  linarith

lemma ConflictGraph.mean_slack_nonneg {n : ℕ} {V : Type*} [Fintype V]
    (G : ConflictGraph (n + 2) V) (union : G.Union) : 0 ≤ G.mean fun y ↦
      G.c (y (0, 0, 0)) (y (0, 1, 0)) * G.c (y (0, 0, 1)) (y (0, 1, 0)) *
        (1 - (G.c (y (0, 1, 0)) (y (1, 0, 0)) + G.c (y (0, 0, 0)) (y (1, 1, 0)) +
          ∑ r : Fin n, (G.c (y (0, 0, 0)) (y (1, r.succ.succ, 0)) +
            G.c (y (0, 1, 0)) (y (1, r.succ.succ, 0)) -
            G.c (y (0, 0, 0)) (y (1, r.succ.succ, 0)) *
              G.c (y (0, 1, 0)) (y (1, r.succ.succ, 0))))) := by
  rw [mean_slack_eq]
  refine sum_nonneg fun π _ ↦ sum_nonneg fun a _ ↦ mul_nonneg (G.partProb_nonneg π a) ?_
  rcases G.c_eq (a (0, 0)) (a (1, 0)) with h | h
  · simp [h]
  exact mul_nonneg (mul_nonneg (G.c_nonneg _ _) (G.c_nonneg _ _))
    (sub_nonneg.mpr ((G.nearWeight_le π _ _).trans (union _ _ h)))

end Rows

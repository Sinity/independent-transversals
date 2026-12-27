import Activity.CapSharp
import Activity.Digits
import Activity.RingCompare

/-!
# Partial choices at positive activity: the statements

`IsSystem`, `IsChoice` and `weight` are those of `Definitions.lean`. At activity `t` a choice of
labels in some of the rows has the weight `∏ t * m v` over its labels, and an empty row has the
weight `1`. The statements below use only these definitions and Mathlib.
-/

open Finset
open scoped Classical

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-- **One row, exact threshold.** The probability that a prescribed row is used is at least
`1 - 1 / √(1 + 4t)` in all systems if and only if `t ≤ τ`. -/
theorem row_threshold : ∃ τ : ℝ, 3.070868 < τ ∧ τ < 3.070873 ∧ ∀ t, 0 < t →
    ((∀ (R : Type) (L : R → Type) [Fintype R] [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r))
      (m : (Σ r, L r) → ℝ), IsSystem G m → ∀ i, 1 - 1 / √(1 + 4 * t) ≤
        (∑ x with IsChoice G univ x ∧ x i ≠ none, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x) /
          ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x) ↔ t ≤ τ) :=
  Neutral.uncapped_threshold

/-- The threshold solves `t / √(1 + 4t) = log ((1 + √(1 + 4t)) / 2)`. Up to it the bound is strict
in every finite system. -/
theorem row_strict (hG : IsSystem G m) {t : ℝ} (ht : 0 < t)
    (hB : t / √(1 + 4 * t) ≤ Real.log ((1 + √(1 + 4 * t)) / 2)) (i : R) :
    1 - 1 / √(1 + 4 * t) <
      (∑ x with IsChoice G univ x ∧ x i ≠ none, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x) /
        ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x :=
  Neutral.occupancy_gt hG ht hB i

/-- **The total weight.** It exceeds the `2n`-th power of the growth rate of long rings. -/
theorem total_weight [Nonempty R] (hG : IsSystem G m) {t : ℝ} (ht : 0 < t)
    (hB : t / √(1 + 4 * t) ≤ Real.log ((1 + √(1 + 4 * t)) / 2)) :
    ((1 + √(1 + 4 * t)) / 2) ^ (2 * Fintype.card R) <
      ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x :=
  Neutral.root_pow_lt hG ht hB

/-- **Graphs.** Rows of `2d` vertices, at most `d` neighbours in the other rows. Give a partial
independent transversal with `k` vertices the weight `(2 / d) ^ k`. The total exceeds `4 ^ n`. -/
theorem partial_transversals [Nonempty R] {d : ℕ} (hd : 0 < d) (G : SimpleGraph (Σ r, L r))
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    (4 : ℝ) ^ Fintype.card R <
      ∑ x with IsChoice G univ x, (2 / d : ℝ) ^ #{r | x r ≠ none} :=
  Neutral.graph_four_pow hd G rows degree

/-- **One row, compared with the ring of the same size.** Up to the threshold every row of every
system with `n` rows is used at least as often as a row of the ring with `n` rows. Here
`ρ = (1 + √(1 + 4t)) / 2`. -/
theorem row_ring (hG : IsSystem G m) {t : ℝ} (ht : 0 < t)
    (hB : t / √(1 + 4 * t) ≤ Real.log ((1 + √(1 + 4 * t)) / 2)) (i : R) :
    let ρ := (1 + √(1 + 4 * t)) / 2
    let n := Fintype.card R
    1 - 1 / √(1 + 4 * t) *
        ((ρ ^ (2 * n) - (ρ - 1) ^ (2 * n)) / (ρ ^ (2 * n) + (ρ - 1) ^ (2 * n))) ≤
      (∑ x with IsChoice G univ x ∧ x i ≠ none, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x) /
        ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x :=
  Neutral.ringOcc_le hG ht hB i

/-- **The total weight, compared with the ring of the same size.** Up to the threshold it is
at least that of the ring with `n` rows. -/
theorem total_ring [Nonempty R] (hG : IsSystem G m) {t : ℝ} (ht : 0 ≤ t)
    (hB : t / √(1 + 4 * t) ≤ Real.log ((1 + √(1 + 4 * t)) / 2)) :
    let ρ := (1 + √(1 + 4 * t)) / 2
    ρ ^ (2 * Fintype.card R) + (ρ - 1) ^ (2 * Fintype.card R) ≤
      ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x :=
  Neutral.ringZ_le hG ht hB

/-- **Graphs, compared with the ring.** The total weight in `partial_transversals` is at least
`4 ^ n + 1`, its value for the ring. -/
theorem partial_transversals_ring [Nonempty R] {d : ℕ} (hd : 0 < d) (G : SimpleGraph (Σ r, L r))
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) :
    (4 : ℝ) ^ Fintype.card R + 1 ≤
      ∑ x with IsChoice G univ x, (2 / d : ℝ) ^ #{r | x r ≠ none} :=
  Neutral.graph_ring hd G rows degree

/-- The label `v` has neighbours of positive mass in at most `q` other rows. -/
def MeetsAtMost (q : ℕ) (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : Prop :=
  ∀ v : Σ r, L r, #{r | ∃ a, r ≠ v.1 ∧ G.Adj v ⟨r, a⟩ ∧ 0 < m ⟨r, a⟩} ≤ q

theorem meetsAtMost_iff (hm : ∀ v, 0 ≤ m v) (q : ℕ) :
    MeetsAtMost q G m ↔ Neutral.Capped q G m := by
  refine forall_congr' fun v ↦ ?_
  unfold Neutral.InRows
  have e : ∀ r, (0 < Neutral.mark (Neutral.nbr G v) m r) ↔
      ∃ a, r ≠ v.1 ∧ G.Adj v ⟨r, a⟩ ∧ 0 < m ⟨r, a⟩ := by
    intro r
    unfold Neutral.mark
    rw [sum_pos_iff_of_nonneg fun a _ ↦ by split_ifs; exacts [hm _, le_rfl]]
    simp only [mem_univ, true_and]
    refine exists_congr fun a ↦ ?_
    unfold Neutral.nbr
    simp only [Set.mem_ofPred_eq]
    split_ifs with h
    · simp [h.1, h.2]
    · simp only [lt_irrefl, false_iff]
      exact fun h' ↦ h ⟨h'.1, h'.2.1⟩
  simp only [e]

/-- **Labels with neighbours in at most `q` rows.** The exact range of `t` for each `q ≥ 1`, with
`r = (√(1 + 4t) - 1) / 2` and `x = r / (1 + 2r)`. -/
theorem row_threshold_of_cap {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    (∀ (R : Type) (L : R → Type) [Fintype R] [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r))
      (m : (Σ r, L r) → ℝ), IsSystem G m → MeetsAtMost q G m → ∀ i, 1 - 1 / √(1 + 4 * t) ≤
        (∑ x with IsChoice G univ x ∧ x i ≠ none, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x) /
          ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x) ↔
    ∀ r x : ℝ, r = (√(1 + 4 * t) - 1) / 2 → x = r / (1 + 2 * r) →
      ((1 + r * x / q) / (1 - x / q)) ^ q ≤ 1 + r := by
  have h := Neutral.occupancy_cap_iff hq ht
  have e : Neutral.CapCondition q (Neutral.par t) ↔
      ∀ r x : ℝ, r = (√(1 + 4 * t) - 1) / 2 → x = r / (1 + 2 * r) →
        ((1 + r * x / q) / (1 - x / q)) ^ q ≤ 1 + r := by
    constructor
    · rintro h r x rfl rfl; exact h
    · intro h; exact h _ _ rfl rfl
  rw [← e, ← h]
  constructor
  · intro H R L _ _ G m hG hc; exact H R L G m hG ((meetsAtMost_iff hG.nonneg q).mpr hc)
  · intro H R L _ _ G m hG hc; exact H R L G m hG ((meetsAtMost_iff hG.nonneg q).mp hc)

/-- For `q = 2` the bound holds exactly up to `t = 2 + √5`. -/
theorem row_threshold_two {t : ℝ} (ht : 0 < t) :
    (∀ (R : Type) (L : R → Type) [Fintype R] [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r))
      (m : (Σ r, L r) → ℝ), IsSystem G m → MeetsAtMost 2 G m → ∀ i, 1 - 1 / √(1 + 4 * t) ≤
        (∑ x with IsChoice G univ x ∧ x i ≠ none, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x) /
          ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x) ↔
    t ≤ 2 + √5 := by
  rw [← Neutral.occupancy_cap_two ht]
  constructor
  · intro H R L _ _ G m hG hc; exact H R L G m hG ((meetsAtMost_iff hG.nonneg 2).mpr hc)
  · intro H R L _ _ G m hG hc; exact H R L G m hG ((meetsAtMost_iff hG.nonneg 2).mp hc)

/-- For `q = 1` the bound holds at every activity. -/
theorem row_of_one (hG : IsSystem G m) (hc : MeetsAtMost 1 G m) {t : ℝ} (ht : 0 < t) (i : R) :
    1 - 1 / √(1 + 4 * t) ≤
      (∑ x with IsChoice G univ x ∧ x i ≠ none, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x) /
        ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x :=
  Neutral.occupancy_cap_one hG ((meetsAtMost_iff hG.nonneg 1).mp hc) ht i

#print axioms row_threshold
#print axioms row_strict
#print axioms total_weight
#print axioms partial_transversals
#print axioms row_ring
#print axioms total_ring
#print axioms partial_transversals_ring
#print axioms row_threshold_of_cap
#print axioms row_threshold_two
#print axioms row_of_one

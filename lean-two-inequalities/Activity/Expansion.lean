import FreeLabel.Choices
import Mathlib.Tactic

/-!
# Partition sums: marks, isolated marks and vacancy increments

`count G m z A` is the partition sum over the rows `A` with vacancy weights `z`.
Marks are a set `S` of labels. Avoiding `S` means that its masses are set to zero.
-/

open Finset Function FreeLabel
open scoped Classical
namespace Neutral

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z : R → ℝ} {A : Finset R}

/-- Masses with the labels of `S` removed. -/
noncomputable def off (S : Set (Σ r, L r)) (m : (Σ r, L r) → ℝ) (v : Σ r, L r) : ℝ :=
  if v ∈ S then 0 else m v

/-- Labels of other rows in conflict with `v`. -/
def nbr (G : SimpleGraph (Σ r, L r)) (v : Σ r, L r) : Set (Σ r, L r) :=
  {u | u.1 ≠ v.1 ∧ G.Adj v u}

/-- The marked mass in a row. -/
noncomputable def mark (S : Set (Σ r, L r)) (m : (Σ r, L r) → ℝ) (r : R) : ℝ :=
  ∑ a, if (⟨r, a⟩ : Σ r, L r) ∈ S then m ⟨r, a⟩ else 0

/-- The ordinary mass in a row. -/
noncomputable def mass (m : (Σ r, L r) → ℝ) (r : R) : ℝ := ∑ a, m ⟨r, a⟩

/-- All conflicts of the labels in `S` are deleted. -/
def strip (G : SimpleGraph (Σ r, L r)) (S : Set (Σ r, L r)) : SimpleGraph (Σ r, L r) where
  Adj u v := G.Adj u v ∧ u ∉ S ∧ v ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem off_nonneg (hm : ∀ v, 0 ≤ m v) (S : Set (Σ r, L r)) (v) : 0 ≤ off S m v := by
  unfold off; split_ifs; exacts [le_rfl, hm v]

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem off_le (hm : ∀ v, 0 ≤ m v) (S : Set (Σ r, L r)) (v) : off S m v ≤ m v := by
  unfold off; split_ifs; exacts [hm v, le_rfl]

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem off_comm (S T : Set (Σ r, L r)) (m : (Σ r, L r) → ℝ) :
    off S (off T m) = off T (off S m) := by
  funext v; unfold off; split_ifs <;> rfl

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem off_empty (m : (Σ r, L r) → ℝ) : off (∅ : Set (Σ r, L r)) m = m := by
  funext v; simp [off]

omit [Fintype R] in
theorem mark_nonneg (hm : ∀ v, 0 ≤ m v) (S : Set (Σ r, L r)) (r : R) : 0 ≤ mark S m r :=
  sum_nonneg fun a _ => by split_ifs; exacts [hm _, le_rfl]

omit [Fintype R] in
theorem mass_off (S : Set (Σ r, L r)) (m : (Σ r, L r) → ℝ) (r : R) :
    mass (off S m) r = mass m r - mark S m r := by
  rw [mass, mass, mark, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by unfold off; split_ifs <;> ring

theorem mark_nbr (v : Σ r, L r) : ∑ r, mark (nbr G v) m r = ∑ u, conflict G v u * m u := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
  simp only [nbr, Set.mem_ofPred_eq, conflict, ite_mul, one_mul, zero_mul]
  congr

/-- The factor of one row vanishes if a marked label is chosen. -/
theorem prod_off (S : Set (Σ r, L r)) (x : ∀ r, Option (L r)) :
    ∏ r, factor (off S m) z A r (x r) =
      if ∀ r, ∀ a ∈ x r, (⟨r, a⟩ : Σ r, L r) ∉ S then ∏ r, factor m z A r (x r) else 0 := by
  split_ifs with h
  · refine prod_congr rfl fun r _ => ?_
    rcases hx : x r with _ | a
    · rfl
    · simp only [factor, off, h r a (by simp [hx]), ite_false]
  · push Not at h
    obtain ⟨r, a, ha, hS⟩ := h
    refine prod_eq_zero (mem_univ r) ?_
    rw [Option.mem_def.mp ha]
    simp [factor, off, hS]

/-- Avoiding the neighbours of a label outside `A`, as a partition sum. -/
theorem free_eq_off (v : Σ r, L r) :
    count G m z A - blocked G m z A v = count G (off (nbr G v) m) z A := by
  rw [← total_free, count, total_congr (g := fun x => if Free G x v then 1 else 0)
    (fun x _ => rfl)]
  simp only [total, mul_one]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_off]
  have e : (∀ r, ∀ a ∈ x r, (⟨r, a⟩ : Σ r, L r) ∉ nbr G v) ↔ Free G x v := by
    unfold Free nbr
    simp only [Set.mem_ofPred_eq, not_and]
    exact ⟨fun h s hs b hb => h s b hb hs, fun h s b hb hs => h s hs b hb⟩
  by_cases h : Free G x v
  · simp only [e, h, ite_true, mul_one]
  · simp only [e, h, ite_false, mul_zero, ite_self]

/-- Expansion at a row in terms of partition sums only. -/
theorem count_row {j : R} (hj : j ∈ A) : count G m z A = z j * count G m z (A.erase j) +
    ∑ a, m ⟨j, a⟩ * count G (off (nbr G ⟨j, a⟩) m) z (A.erase j) := by
  rw [count_eq hj]
  congr 1
  exact sum_congr rfl fun a _ => by rw [free_eq_off _]

theorem count_insert {j : R} (hj : j ∉ A) : count G m z (insert j A) = z j * count G m z A +
    ∑ a, m ⟨j, a⟩ * count G (off (nbr G ⟨j, a⟩) m) z A := by
  rw [count_row (mem_insert_self j A), erase_insert hj]

/-- **Vacancy expansion.** Multilinearity in the vacancy weights. -/
theorem count_add (G : SimpleGraph (Σ r, L r)) (z d : R → ℝ) (A : Finset R) :
    ∀ m : (Σ r, L r) → ℝ, count G m (fun r => z r + d r) A =
      ∑ B ∈ A.powerset, (∏ i ∈ B, d i) * count G m z (A \ B) := by
  induction A using Finset.induction_on with
  | empty => intro m; simp [count_empty]
  | insert j A hj ih =>
    intro m
    rw [count_insert hj, sum_powerset_insert hj, ih m]
    simp only [ih]
    have h1 : ∀ B ∈ A.powerset, (∏ i ∈ B, d i) * count G m z (insert j A \ B) =
        z j * ((∏ i ∈ B, d i) * count G m z (A \ B)) + ∑ a, m ⟨j, a⟩ *
          ((∏ i ∈ B, d i) * count G (off (nbr G ⟨j, a⟩) m) z (A \ B)) := by
      intro B hB
      have hjB : j ∉ B := fun h => hj (mem_powerset.mp hB h)
      rw [insert_sdiff_of_notMem _ hjB, count_insert (fun h => hj (mem_sdiff.mp h).1),
        mul_add, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun a _ => by ring
    have h2 : ∀ B ∈ A.powerset, (∏ i ∈ insert j B, d i) * count G m z (insert j A \ insert j B) =
        d j * ((∏ i ∈ B, d i) * count G m z (A \ B)) := by
      intro B hB
      have hjB : j ∉ B := fun h => hj (mem_powerset.mp hB h)
      rw [prod_insert hjB, insert_sdiff_insert, sdiff_insert_of_notMem hj]
      ring
    have h3 : ∑ a, m ⟨j, a⟩ * ∑ B ∈ A.powerset,
        (∏ i ∈ B, d i) * count G (off (nbr G ⟨j, a⟩) m) z (A \ B) =
        ∑ B ∈ A.powerset, ∑ a, m ⟨j, a⟩ *
          ((∏ i ∈ B, d i) * count G (off (nbr G ⟨j, a⟩) m) z (A \ B)) := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => mul_sum ..
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_add_distrib, ← mul_sum, ← mul_sum, h3]
    ring

/-- Conflicts of zero-mass labels are irrelevant. -/
theorem count_strip_off (S : Set (Σ r, L r)) :
    count (strip G S) (off S m) z A = count G (off S m) z A := by
  simp only [count, total, mul_one]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_off]
  by_cases h : ∀ r, ∀ a ∈ x r, (⟨r, a⟩ : Σ r, L r) ∉ S
  · have e : Compatible (strip G S) x ↔ Compatible G x := by
      constructor
      · intro hc r s hrs a ha b hb hadj
        exact hc r s hrs a ha b hb ⟨hadj, h r a ha, h s b hb⟩
      · intro hc r s hrs a ha b hb hadj
        exact hc r s hrs a ha b hb hadj.1
    simp only [e]
  · simp only [h, ite_false, ite_self]

/-- Deleting conflicts can only increase a partition sum. -/
theorem count_le_strip (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) (S : Set (Σ r, L r)) :
    count G m z A ≤ count (strip G S) m z A := by
  simp only [count, total, mul_one]
  refine sum_le_sum fun x _ => ?_
  have hp := prod_factor_nonneg (A := A) hm hz x
  by_cases h : Compatible G x
  · have : Compatible (strip G S) x := fun r s hrs a ha b hb hadj => h r s hrs a ha b hb hadj.1
    simp only [h, this, ite_true, le_rfl]
  · simp only [h, ite_false]
    split_ifs
    exacts [hp, le_rfl]

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem nbr_strip_of_mem {S : Set (Σ r, L r)} {v : Σ r, L r} (hv : v ∈ S) :
    nbr (strip G S) v = ∅ := by
  ext u; simp [nbr, strip, hv]

omit [Fintype R] in
theorem mark_off_nbr_strip (S : Set (Σ r, L r)) (v : Σ r, L r) (m : (Σ r, L r) → ℝ) :
    mark S (off (nbr (strip G S) v) m) = mark S m := by
  funext r
  refine sum_congr rfl fun a _ => ?_
  by_cases h : (⟨r, a⟩ : Σ r, L r) ∈ S <;> simp [h, off, nbr, strip]

/-- **Isolated marks act as vacancy weight.** -/
theorem count_isolated (S : Set (Σ r, L r)) (z : R → ℝ) (A : Finset R) :
    ∀ m : (Σ r, L r) → ℝ, count (strip G S) m z A =
      count (strip G S) (off S m) (fun r => z r + mark S m r) A := by
  induction A using Finset.induction_on with
  | empty => intro m; simp [count_empty]
  | insert j A hj ih =>
    intro m
    rw [count_insert hj, count_insert hj, add_mul, add_assoc, ← ih m]
    congr 1
    rw [mark, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : (⟨j, a⟩ : Σ r, L r) ∈ S
    · simp only [h, ite_true, nbr_strip_of_mem h, off_empty, off, zero_mul, add_zero]
    · rw [ih (off (nbr (strip G S) ⟨j, a⟩) m), mark_off_nbr_strip, off_comm]
      simp only [h, ite_false, zero_mul, zero_add]
      simp only [off, h, ite_false]

theorem load_strip (hm : ∀ v, 0 ≤ m v) (S : Set (Σ r, L r)) (v : Σ r, L r) :
    ∑ u, conflict (strip G S) v u * off S m u ≤ ∑ u, conflict G v u * m u := by
  refine sum_le_sum fun u _ => ?_
  have h1 : conflict (strip G S) v u ≤ conflict G v u := by
    unfold conflict
    by_cases h : u.1 ≠ v.1 ∧ (strip G S).Adj v u
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.1⟩]
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  exact mul_le_mul h1 (off_le hm S u) (off_nonneg hm S u) (conflict_nonneg _ _)

/-! ### Caps on the number of rows met by a label -/

/-- The labels of `S` with positive mass lie in at most `q` rows. -/
def InRows (q : ℕ) (S : Set (Σ r, L r)) (m : (Σ r, L r) → ℝ) : Prop :=
  #{r | 0 < mark S m r} ≤ q

/-- Every label meets at most `q` rows. -/
def Capped (q : ℕ) (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : Prop :=
  ∀ v, InRows q (nbr G v) m

theorem InRows.mono {q : ℕ} {S S' : Set (Σ r, L r)} {m m' : (Σ r, L r) → ℝ}
    (h : InRows q S m) (hle : ∀ r, mark S' m' r ≤ mark S m r) : InRows q S' m' := by
  refine (card_le_card fun r hr => ?_).trans h
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  exact hr.trans_le (hle r)

theorem Capped.strip {q : ℕ} {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}
    (hm : ∀ v, 0 ≤ m v) (h : Capped q G m) (S : Set (Σ r, L r)) :
    Capped q (strip G S) (off S m) := by
  refine fun v => (h v).mono fun r => sum_le_sum fun a _ => ?_
  by_cases h1 : (⟨r, a⟩ : Σ r, L r) ∈ nbr (Neutral.strip G S) v
  · have h2 : (⟨r, a⟩ : Σ r, L r) ∈ nbr G v := ⟨h1.1, h1.2.1⟩
    simp only [h1, h2, ite_true]
    exact off_le hm S _
  · simp only [h1, ite_false]
    split_ifs
    exacts [hm _, le_rfl]

end Neutral

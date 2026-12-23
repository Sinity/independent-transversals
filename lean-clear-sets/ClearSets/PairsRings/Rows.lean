module

public import ClearSets.Basic
public import ClearSets.PairsRings.Matrix
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pairs and rings

Every label has a main row, one in which its load is largest. `mainWeight` and `mainConflicts` are
the weights `w` and `M` of `ClearSets.PairsRings.Matrix`. Their defects have at most the sum `20 X`
(`sum_total_le`), where `X` is the excess. Each good row is cut into two halves, one for each of its
two edges (`exists_cut`). What is kept are the conflicts between main labels on heavy pairs, and
between the right halves on edges of good rows.

`exists_pairs_and_rings`: after splitting labels, conflicts of weight at most `160 X` can be removed
so that the other ones lie in pairs of rows and between halves of rows that are matched. In `weight`
every conflict is counted twice.
-/

@[expose] public section

namespace ClearSets.PairsRings

open Finset
open scoped Classical

/-! ## Cutting a row -/

theorem exists_rates {s t : ℝ} (ht : 0 ≤ t) :
    ∃ α β γ : ℝ, (0 ≤ α ∧ α ≤ 1) ∧ (0 ≤ β ∧ β ≤ 1) ∧ (0 ≤ γ ∧ γ ≤ 1) ∧
      α * s + β * t + γ * (1 - s - t) = 1/2 ∧ (1 - α) * s ≤ max (s - 1/2) 0 ∧
      β * t ≤ max (t - 1/2) 0 := by
  rcases le_or_gt (1/2) s with h1 | h1
  · have h2 : 1/2/s * s = 1/2 := div_mul_cancel₀ _ (by linarith)
    refine ⟨1/2/s, 0, 0, ⟨by positivity, (div_le_one (by linarith)).mpr h1⟩, by simp, by simp,
      by linarith, le_max_of_le_left (by linarith), by simp⟩
  rcases le_or_gt (1/2) t with h2 | h2
  · have h3 : (t - 1/2)/t * t = t - 1/2 := div_mul_cancel₀ _ (by linarith)
    exact ⟨1, (t - 1/2)/t, 1, by simp, ⟨div_nonneg (by linarith) ht,
      (div_le_one (by linarith)).mpr (by linarith)⟩, by simp, by linarith, by simp,
      le_max_of_le_left h3.le⟩
  · have h3 : (1/2 - s)/(1 - s - t) * (1 - s - t) = 1/2 - s := div_mul_cancel₀ _ (by linarith)
    exact ⟨1, 0, (1/2 - s)/(1 - s - t), by simp, by simp, ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩, by linarith, by simp, by simp⟩

variable {I V : Type*} [Fintype I] [Fintype V]

/-- A row can be cut into halves such that the first one contains the labels in `S`, as far as there
is room, and the second one those in `T`. -/
theorem exists_half {m : V → ℝ} (h0 : ∀ v, 0 ≤ m v) (h1 : ∑ v, m v = 1) {S T : V → Prop}
    (hST : ∀ v, S v → ¬ T v) :
    ∃ f : V → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ m v) ∧ ∑ v, f v = 1/2 ∧
      ∑ v, (if S v then m v - f v else 0) ≤ max ((∑ v, if S v then m v else 0) - 1/2) 0 ∧
      ∑ v, (if T v then f v else 0) ≤ max ((∑ v, if T v then m v else 0) - 1/2) 0 := by
  have ht : 0 ≤ ∑ v, if T v then m v else 0 := sum_nonneg fun v _ => by split_ifs <;> simp [h0]
  obtain ⟨α, β, γ, hα, hβ, hγ, h2, h3, h4⟩ := exists_rates (s := ∑ v, if S v then m v else 0) ht
  refine ⟨fun v => (if S v then α else if T v then β else γ) * m v, fun v => ?_, ?_, ?_, ?_⟩
  · have h5 : ∀ r : ℝ, 0 ≤ r ∧ r ≤ 1 → 0 ≤ r * m v ∧ r * m v ≤ m v := fun r hr =>
      ⟨mul_nonneg hr.1 (h0 v), mul_le_of_le_one_left (h0 v) hr.2⟩
    simp only
    split_ifs
    exacts [h5 α hα, h5 β hβ, h5 γ hγ]
  · rw [← h2, ← h1]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h5 : S v
    · simp [h5, hST v h5]
    · by_cases h6 : T v <;> simp [h5, h6]
  · refine le_trans (le_of_eq ?_) h3
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases h5 : S v <;> simp [h5]
    ring
  · refine le_trans (le_of_eq ?_) h4
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases h6 : T v
    · have h5 : ¬ S v := fun h5 => hST v h5 h6
      simp [h5, h6]
    · simp [h6]

/-! ## Main rows -/

variable {μ : I → V → ℝ} {G : SimpleGraph (I × V)} {r : I × V → I}

/-- The weight of the labels of the row `i` with main row `j`. -/
noncomputable def mainWeight (μ : I → V → ℝ) (r : I × V → I) (i j : I) : ℝ :=
  ∑ u, if r (i, u) = j then μ i u else 0

/-- A conflict between labels in the main rows of each other. -/
def MainAdj (G : SimpleGraph (I × V)) (r : I × V → I) (p q : I × V) : Prop :=
  G.Adj p q ∧ r p = q.1 ∧ r q = p.1

/-- The weight of these conflicts between the rows `i` and `j`. -/
noncomputable def mainConflicts (μ : I → V → ℝ) (G : SimpleGraph (I × V)) (r : I × V → I)
    (i j : I) : ℝ := ∑ u, ∑ v, if MainAdj G r (i, u) (j, v) then μ i u * μ j v else 0

omit [Fintype I] [Fintype V] in
theorem mainAdj_comm {p q : I × V} : MainAdj G r p q ↔ MainAdj G r q p := by
  unfold MainAdj
  rw [G.adj_comm, and_comm (a := r p = q.1)]

omit [Fintype I] in
theorem mainConflicts_comm (i j : I) : mainConflicts μ G r i j = mainConflicts μ G r j i := by
  unfold mainConflicts
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [mainAdj_comm (p := (i, v)), mul_comm]

variable (hS : System μ G)
include hS

theorem load_nonneg (p : I × V) (k : I) : 0 ≤ load μ G p k :=
  sum_nonneg fun v _ => by split_ifs <;> simp [hS.nonneg]

theorem load_le (p : I × V) (k : I) : load μ G p k ≤ 1/2 :=
  (single_le_sum (fun k _ => load_nonneg hS p k) (mem_univ k)).trans (hS.sum_load p)

theorem part_le {g : V → ℝ} (hg : ∀ u, 0 ≤ g u) (i j : I) :
    ∑ u, ∑ v, (if MainAdj G r (i, u) (j, v) then g u * μ j v else 0) ≤
      1/2 * ∑ u, if r (i, u) = j then g u else 0 := by
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  by_cases h1 : r (i, u) = j
  · rw [ite_eq_left h1, mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (load_le hS (i, u) j) (hg u))
    rw [load, mul_sum]
    refine sum_le_sum fun v _ => ?_
    have h2 := mul_nonneg (hg u) (hS.nonneg j v)
    by_cases h3 : G.Adj (i, u) (j, v)
    · rw [ite_eq_left h3]
      split_ifs <;> linarith
    · rw [ite_eq_right h3, ite_eq_right fun h => h3 h.1, mul_zero]
  · rw [ite_eq_right h1, mul_zero]
    exact (sum_eq_zero fun v _ => ite_eq_right fun h => h1 h.2.1).le

theorem mainConflicts_self (i : I) : mainConflicts μ G r i i = 0 :=
  sum_eq_zero fun u _ => sum_eq_zero fun v _ =>
    ite_eq_right fun h => hS.row_ne (i, u) (i, v) h.1 rfl

theorem isMain : Main (mainWeight μ r) (mainConflicts μ G r) where
  nonneg i j := sum_nonneg fun u _ => sum_nonneg fun v _ => by
    split_ifs
    exacts [mul_nonneg (hS.nonneg _ _) (hS.nonneg _ _), le_rfl]
  symm := mainConflicts_comm
  le_half i j := (part_le hS (hS.nonneg i) i j).trans_eq (by rw [mainWeight]; ring)
  le_mul i j := by
    rw [mainConflicts, mainWeight, mainWeight, sum_mul_sum]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    by_cases h1 : MainAdj G r (i, u) (j, v)
    · rw [ite_eq_left h1, ite_eq_left h1.2.1, ite_eq_left h1.2.2]
    · rw [ite_eq_right h1]
      exact mul_nonneg (by split_ifs <;> simp [hS.nonneg]) (by split_ifs <;> simp [hS.nonneg])
  sum_eq i := by
    unfold mainWeight
    rw [sum_comm, ← hS.sum_one i]
    exact sum_congr rfl fun u _ => by simp

/-- A conflict is counted once from each side, if the other row is the main one. -/
theorem le_sum_main : ∑ p : I × V, μ p.1 p.2 * (2 * load μ G p (r p) - ∑ k, load μ G p k) ≤
    ∑ i, ∑ j, mainConflicts μ G r i j := by
  have h1 : ∑ i, ∑ j, mainConflicts μ G r i j =
      ∑ p : I × V, ∑ q : I × V, if MainAdj G r p q then μ p.1 p.2 * μ q.1 q.2 else 0 := by
    simp only [Fintype.sum_prod_type, mainConflicts]
    exact sum_congr rfl fun i _ => sum_comm
  have h2 : ∀ p : I × V, μ p.1 p.2 * load μ G p (r p) =
      ∑ q : I × V, if G.Adj p q ∧ r p = q.1 then μ p.1 p.2 * μ q.1 q.2 else 0 := fun p => by
    rw [Fintype.sum_prod_type, load, mul_sum, sum_eq_single (r p)]
    · exact sum_congr rfl fun v _ => by simp
    · exact fun k _ hk => sum_eq_zero fun v _ => ite_eq_right fun h => hk h.2.symm
    · exact fun h => absurd (mem_univ _) h
  have h3 : ∀ p : I × V, μ p.1 p.2 * ∑ k, load μ G p k =
      ∑ q : I × V, if G.Adj p q then μ p.1 p.2 * μ q.1 q.2 else 0 := fun p => by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [load, mul_sum]
    exact sum_congr rfl fun v _ => by simp
  have h4 : ∑ p : I × V, μ p.1 p.2 * load μ G p (r p) = ∑ p : I × V, ∑ q : I × V,
      if G.Adj p q ∧ r q = p.1 then μ p.1 p.2 * μ q.1 q.2 else 0 := by
    simp only [h2]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [G.adj_comm, mul_comm]
  have h5 : ∑ p : I × V, μ p.1 p.2 * (2 * load μ G p (r p) - ∑ k, load μ G p k) =
      ∑ p : I × V, μ p.1 p.2 * load μ G p (r p) + ∑ p : I × V, μ p.1 p.2 * load μ G p (r p) -
        ∑ p : I × V, μ p.1 p.2 * ∑ k, load μ G p k := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  rw [h5, h1]
  nth_rw 2 [h4]
  simp only [h2, h3]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
  have h6 := mul_nonneg (hS.nonneg p.1 p.2) (hS.nonneg q.1 q.2)
  unfold MainAdj
  by_cases h7 : G.Adj p q <;> by_cases h8 : r p = q.1 <;> by_cases h9 : r q = p.1 <;>
    simp [h7, h8, h9, h6]

/-- Inequality (5). -/
theorem sum_total_le (hr : ∀ p k, load μ G p k ≤ load μ G p (r p)) :
    ∑ i, total (mainWeight μ r) (mainConflicts μ G r) i ≤ 20 * excess μ G := by
  have h1 : ∑ i, total (mainWeight μ r) (mainConflicts μ G r) i =
      2 * (∑ _i : I, 1/2 - ∑ i, ∑ j, mainConflicts μ G r i j) := by
    have h2 : ∑ i, ∑ j, (mainWeight μ r i j / 2 - mainConflicts μ G r i j) =
        ∑ _i : I, 1/2 - ∑ i, ∑ j, mainConflicts μ G r i j := by
      simp only [sum_sub_distrib, ← sum_div, (isMain hS).sum_eq]
    simp only [total, defect]
    rw [← h2, two_mul]
    nth_rw 3 [sum_comm]
    simp only [← sum_add_distrib]
  have h3 : ∀ m : ℝ, ∑ _i : I, m = ∑ p : I × V, μ p.1 p.2 * m := fun m => by
    rw [Fintype.sum_prod_type]
    simp only [← sum_mul, hS.sum_one]
    simp
  have h4 : 10 * excess μ G =
      ∑ p : I × V, μ p.1 p.2 * (10 * (∏ k, (1 - load μ G p k) - 1/2)) := by
    have h5 := h3 (1/2)
    simp only [excess, free, sum_sub_distrib]
    rw [h5, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => by ring
  have h5 : ∑ _i : I, 1/2 - ∑ p : I × V, μ p.1 p.2 * (2 * load μ G p (r p) - ∑ k, load μ G p k) ≤
      10 * excess μ G := by
    rw [h3, h4, ← sum_sub_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (hS.nonneg _ _)
    have h6 := one_label (load μ G p) (r p) (load_nonneg hS p) (hr p) (hS.sum_load p)
    linarith
  linarith [le_sum_main hS (r := r)]

/-- The two halves of every row: `s j` is the half of a good row that belongs to its edge to the
row `j`. -/
theorem exists_cut (i : I) : ∃ (ν : V × Bool → ℝ) (s : I → Bool), (∀ x, 0 ≤ ν x) ∧
    (∀ v, ν (v, true) + ν (v, false) = μ i v) ∧ (∀ b, ∑ v, ν (v, b) = 1/2) ∧
    (Good (mainWeight μ r) (mainConflicts μ G r) i →
      (∀ j l, 1/8 < mainConflicts μ G r i j → 1/8 < mainConflicts μ G r i l → s j = s l → j = l) ∧
      ∀ j, 1/8 < mainConflicts μ G r i j →
        ∑ v, (if r (i, v) = j then μ i v - ν (v, s j) else 0) ≤
          max (mainWeight μ r i j - 1/2) 0) := by
  have key : ∀ S T : V → Prop, (∀ v, S v → ¬ T v) → ∃ ν : V × Bool → ℝ, (∀ x, 0 ≤ ν x) ∧
      (∀ v, ν (v, true) + ν (v, false) = μ i v) ∧ (∀ b, ∑ v, ν (v, b) = 1/2) ∧
      ∑ v, (if S v then μ i v - ν (v, true) else 0) ≤
        max ((∑ v, if S v then μ i v else 0) - 1/2) 0 ∧
      ∑ v, (if T v then μ i v - ν (v, false) else 0) ≤
        max ((∑ v, if T v then μ i v else 0) - 1/2) 0 := by
    intro S T hST
    obtain ⟨f, h1, h2, h3, h4⟩ := exists_half (hS.nonneg i) (hS.sum_one i) hST
    refine ⟨fun x => if x.2 then f x.1 else μ i x.1 - f x.1, ?_, fun v => by simp, ?_,
      by simpa using! h3, by simpa using! h4⟩
    · rintro ⟨v, b⟩
      cases b <;> simp [h1 v]
    · intro b
      cases b
      · simp only [Bool.false_eq_true, ite_false, sum_sub_distrib, hS.sum_one, h2]
        norm_num
      · simpa using h2
  by_cases hi : Good (mainWeight μ r) (mainConflicts μ G r) i
  · obtain ⟨j, l, hjl, hj, hl, hall⟩ := (isMain hS).two_big hi
    obtain ⟨ν, h1, h2, h3, h4, h5⟩ := key (fun v => r (i, v) = j) (fun v => r (i, v) = l)
      fun v h6 h7 => hjl (h6.symm.trans h7)
    refine ⟨ν, fun k => decide (k = j), h1, h2, h3, fun _ => ⟨fun a b ha hb hab => ?_,
      fun a ha => ?_⟩⟩
    · rcases hall a ha with rfl | rfl <;> rcases hall b hb with rfl | rfl <;>
        simp_all [eq_comm]
    · rcases hall a ha with rfl | rfl
      · simpa [mainWeight] using h4
      · simpa [mainWeight, hjl.symm] using h5
  · obtain ⟨ν, h1, h2, h3, -⟩ := key (fun _ => False) (fun _ => False) (by simp)
    exact ⟨ν, fun _ => true, h1, h2, h3, fun h => absurd h hi⟩

omit hS in
/-- A relation with at most one partner for each element is a partial function. -/
theorem exists_option {α β : Type*} (R : α → β → Prop) (h : ∀ a b c, R a b → R a c → b = c) :
    ∃ f : α → Option β, ∀ a b, f a = some b ↔ R a b := by
  refine ⟨fun a => if h : ∃ b, R a b then some h.choose else none, fun a b => ?_⟩
  by_cases h1 : ∃ b, R a b
  · simp only [h1, dite_true, Option.some.injEq]
    exact ⟨fun h2 => h2 ▸ h1.choose_spec, h a _ _ h1.choose_spec⟩
  · simp only [h1, dite_false, reduceCtorEq, false_iff]
    exact fun h2 => h1 ⟨b, h2⟩

/-- **Pairs and rings.** After splitting labels, conflicts of weight at most `160 X` can be removed
so that every other conflict lies within a pair of rows or between two halves that are matched. Two
rows have at most one pair of matched halves. -/
theorem exists_pairs_and_rings :
    ∃ (ν : I → V × Bool → ℝ) (K : SimpleGraph (I × (V × Bool))) (pair : I → Option I)
      (link : I × Bool → Option (I × Bool)),
      (∀ i x, 0 ≤ ν i x) ∧ (∀ i v, ν i (v, true) + ν i (v, false) = μ i v) ∧
      (∀ i u a k v b, K.Adj (i, (u, a)) (k, (v, b)) → G.Adj (i, u) (k, v)) ∧
      (∀ i k, pair i = some k → pair k = some i ∧ k ≠ i) ∧
      (∀ x y, link x = some y → link y = some x ∧ y.1 ≠ x.1 ∧ pair x.1 = none) ∧
      (∀ i k a b a' b', link (i, a) = some (k, b) → link (i, a') = some (k, b') → a = a') ∧
      (∀ i, pair i = none → ∀ b, ∑ v, ν i (v, b) = 1/2) ∧
      (∀ i u a k v b, K.Adj (i, (u, a)) (k, (v, b)) →
        pair i = some k ∨ link (i, a) = some (k, b)) ∧
      weight ν (G.comap (fun p : I × (V × Bool) => (p.1, p.2.1)) \ K) ≤ 320 * excess μ G := by
  have hr : ∀ p, ∃ j, ∀ k, load μ G p k ≤ load μ G p j := fun p =>
    haveI : Nonempty I := ⟨p.1⟩
    Finite.exists_max (load μ G p)
  choose r hr using hr
  have hM := isMain hS (r := r)
  choose ν s h0 h1 h2 h3 using exists_cut hS (r := r)
  let M := mainConflicts μ G r
  let E := fun i k => Good (mainWeight μ r) M i ∧ Good (mainWeight μ r) M k ∧ 1/8 < M i k
  have hMs : ∀ i k, M i k = M k i := hM.symm
  have hne : ∀ i k, 0 < M i k → k ≠ i := by
    rintro i k h4 rfl
    exact h4.ne' (mainConflicts_self hS k)
  have hE : ∀ {i k}, E i k → E k i := fun h => ⟨h.2.1, h.1, hMs _ _ ▸ h.2.2⟩
  let K : SimpleGraph (I × (V × Bool)) :=
    { Adj := fun p q => MainAdj G r (p.1, p.2.1) (q.1, q.2.1) ∧ (5/16 < M p.1 q.1 ∨
        E p.1 q.1 ∧ p.2.2 = s p.1 q.1 ∧ q.2.2 = s q.1 p.1)
      symm := ⟨fun p q h => ⟨mainAdj_comm.mp h.1, h.2.imp (fun h => hMs _ _ ▸ h)
        fun h => ⟨hE h.1, h.2.2, h.2.1⟩⟩⟩
      loopless := ⟨fun p h => hS.row_ne _ _ h.1.1 rfl⟩ }
  obtain ⟨pair, hpair⟩ := exists_option (fun i k => 5/16 < M i k)
    fun i j k hj hk => hM.heavy_unique hj hk
  obtain ⟨link, hlink⟩ := exists_option
    (fun x y : I × Bool => E x.1 y.1 ∧ x.2 = s x.1 y.1 ∧ y.2 = s y.1 x.1) (by
      rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ ⟨h4, h5, h6⟩ ⟨h7, h8, h9⟩
      simp only at h4 h5 h6 h7 h8 h9
      obtain rfl := (h3 i h4.1).1 j k h4.2.2 h7.2.2 (h5.symm.trans h8)
      rw [h6, h9])
  refine ⟨ν, K, pair, link, h0, h1, fun i u a k v b h => h.1.1, fun i k h => ?_, fun x y h => ?_,
    fun i k a b a' b' h h' => ((hlink _ _).mp h).2.1.trans ((hlink _ _).mp h').2.1.symm,
    fun i _ => h2 i, fun i u a k v b h => h.2.imp (hpair i k).mpr (hlink (i, a) (k, b)).mpr, ?_⟩
  · rw [hpair] at h ⊢
    exact ⟨hMs i k ▸ h, hne i k (by linarith)⟩
  · rw [hlink] at h ⊢
    refine ⟨⟨hE h.1, h.2.2, h.2.1⟩, hne _ _ (by linarith [h.1.2.2]), ?_⟩
    exact Option.eq_none_iff_forall_ne_some.mpr fun k hk => h.1.1.1 ⟨k, (hpair _ _).mp hk⟩
  -- the kept weight between two rows
  let k := fun i j => ∑ x : V × Bool, ∑ y : V × Bool,
    if K.Adj (i, x) (j, y) then ν i x * ν j y else 0
  have hν : ∀ i x j y, 0 ≤ ν i x * ν j y := fun i x j y => mul_nonneg (h0 i x) (h0 j y)
  have ht : ∀ i x j y, 0 ≤ if K.Adj (i, x) (j, y) then ν i x * ν j y else 0 := fun i x j y => by
    split_ifs
    exacts [hν i x j y, le_rfl]
  have h4 : ∀ i j, 0 ≤ k i j := fun i j => sum_nonneg fun x _ => sum_nonneg fun y _ => ht i x j y
  have hle : ∀ i v b, ν i (v, b) ≤ μ i v := fun i v b => by
    have h5 := h0 i (v, true)
    have h6 := h0 i (v, false)
    cases b <;> linarith [h1 i v]
  have h5 : ∀ i j, 5/16 < M i j → M i j ≤ k i j := by
    intro i j hij
    simp only [M, mainConflicts, k, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    by_cases h6 : MainAdj G r (i, u) (j, v)
    · have h7 : ∀ a b, K.Adj (i, (u, a)) (j, (v, b)) := fun a b => ⟨h6, .inl hij⟩
      simp only [h6, h7, ite_true, ← h1]
      exact le_of_eq (by ring)
    · have h7 : ∀ a b, ¬ K.Adj (i, (u, a)) (j, (v, b)) := fun a b h => h6 h.1
      simp [h6, h7]
  have h6 : ∀ i j, Good (mainWeight μ r) M i → Good (mainWeight μ r) M j → 1/8 < M i j →
      M i j - max (mainWeight μ r i j / 2 - 1/4) 0 - max (mainWeight μ r j i / 2 - 1/4) 0 ≤
        k i j := by
    intro i j hi hj hij
    have hji : 1/8 < M j i := hMs i j ▸ hij
    have h7 : ∑ u, ∑ v, (if MainAdj G r (i, u) (j, v) then
        ν i (u, s i j) * ν j (v, s j i) else 0) ≤ k i j := by
      simp only [k, Fintype.sum_prod_type]
      refine sum_le_sum fun u _ => ?_
      refine le_trans (sum_le_sum fun v _ => ?_) (single_le_sum
        (f := fun a => ∑ v, ∑ b, if K.Adj (i, (u, a)) (j, (v, b)) then ν i (u, a) * ν j (v, b)
          else 0) (fun a _ => sum_nonneg fun v _ => sum_nonneg fun b _ => ht i (u, a) j (v, b))
        (mem_univ (s i j)))
      refine le_trans (le_of_eq ?_) (single_le_sum
        (f := fun b => if K.Adj (i, (u, s i j)) (j, (v, b)) then ν i (u, s i j) * ν j (v, b) else 0)
        (fun b _ => ht i (u, s i j) j (v, b)) (mem_univ (s j i)))
      exact if_congr ⟨fun h => ⟨h, .inr ⟨⟨hi, hj, hij⟩, rfl, rfl⟩⟩, fun h => h.1⟩ rfl rfl
    have hmax : ∀ w : ℝ, 1/2 * max (w - 1/2) 0 = max (w/2 - 1/4) 0 := fun w => by
      rw [mul_max_of_nonneg _ _ (by norm_num), mul_zero]
      congr 1
      ring
    have h8 := (part_le hS (r := r) (g := fun u => μ i u - ν i (u, s i j))
      (fun u => sub_nonneg.mpr (hle i u _)) i j).trans
        (mul_le_mul_of_nonneg_left ((h3 i hi).2 j hij) (by norm_num))
    have h9 := (part_le hS (r := r) (g := fun u => μ j u - ν j (u, s j i))
      (fun u => sub_nonneg.mpr (hle j u _)) j i).trans
        (mul_le_mul_of_nonneg_left ((h3 j hj).2 i hji) (by norm_num))
    rw [hmax] at h8 h9
    rw [sum_comm] at h9
    have h10 : M i j ≤ ∑ u, ∑ v, (if MainAdj G r (i, u) (j, v) then
          ν i (u, s i j) * ν j (v, s j i) else 0) +
        ∑ u, ∑ v, (if MainAdj G r (i, u) (j, v) then (μ i u - ν i (u, s i j)) * μ j v else 0) +
        ∑ u, ∑ v, (if MainAdj G r (j, v) (i, u) then (μ j v - ν j (v, s j i)) * μ i u else 0) := by
      simp only [M, mainConflicts, ← sum_add_distrib]
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      by_cases h11 : MainAdj G r (i, u) (j, v)
      · simp only [h11, mainAdj_comm.mp h11, ite_true]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hle i u (s i j))) (sub_nonneg.mpr (hle j v (s j i)))]
      · simp [h11, mainAdj_comm (p := (j, v))]
    linarith
  have h7 := hM.kept_bound h4 h5 h6
  have h8 := sum_total_le hS hr
  have h9 : weight ν (G.comap (fun p : I × (V × Bool) => (p.1, p.2.1)) \ K) =
      weight ν (G.comap fun p : I × (V × Bool) => (p.1, p.2.1)) - ∑ i, ∑ j, k i j := by
    have h10 : ∑ i, ∑ j, k i j = weight ν K := by
      simp only [weight, Fintype.sum_prod_type (f := fun p : I × (V × Bool) => _), k]
      exact sum_congr rfl fun i _ => sum_comm
    rw [h10, weight, weight, weight, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases h11 : K.Adj p q
    · have h12 : G.Adj (p.1, p.2.1) (q.1, q.2.1) := h11.1.1
      simp [SimpleGraph.sdiff_adj, h11, h12]
    · simp [SimpleGraph.sdiff_adj, h11]
  have h10 : weight ν (G.comap fun p : I × (V × Bool) => (p.1, p.2.1)) ≤ ∑ _i : I, 1/2 := by
    have h11 : ∀ p : I × (V × Bool), ∑ q : I × (V × Bool),
        (if (G.comap fun p : I × (V × Bool) => (p.1, p.2.1)).Adj p q then
          ν p.1 p.2 * ν q.1 q.2 else 0) = ν p.1 p.2 * ∑ j, load μ G (p.1, p.2.1) j := by
      intro p
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type, load, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_bool, ← h1 j v]
      by_cases h12 : G.Adj (p.1, p.2.1) (j, v)
      · simp [SimpleGraph.comap_adj, h12, mul_add]
      · simp [SimpleGraph.comap_adj, h12]
    refine (sum_le_sum fun p _ => (h11 p).trans_le (mul_le_mul_of_nonneg_left
      (hS.sum_load (p.1, p.2.1)) (h0 p.1 p.2))).trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp only [← sum_mul, Fintype.sum_prod_type, Fintype.sum_bool, h1, hS.sum_one, one_mul]
  rw [sum_sub_distrib] at h7
  linarith

end ClearSets.PairsRings

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Choices with free labels

The rows form a finite type `R`, row `r` has the labels `L r`, and `m v` is the mass of the label
`v`. A choice takes from every row a label or the free label `none`. The free label of row `r` has
mass `z r` and no conflicts. `total G m z A f` is the weighted sum of `f` over all choices without
conflicts in the rows of `A`. The rows outside `A` are empty and take `none`, with weight `1`.
-/

@[expose] public section

namespace FreeLabel

open Finset Function
open scoped Classical

variable {R : Type*} {L : R → Type*}

/-- No two chosen labels are in conflict. -/
def Compatible (G : SimpleGraph (Σ r, L r)) (x : ∀ r, Option (L r)) : Prop :=
  ∀ r s, r ≠ s → ∀ a ∈ x r, ∀ b ∈ x s, ¬ G.Adj ⟨r, a⟩ ⟨s, b⟩

/-- The label `v` is in conflict with no label chosen in another row. -/
def Free (G : SimpleGraph (Σ r, L r)) (x : ∀ r, Option (L r)) (v : Σ r, L r) : Prop :=
  ∀ s, s ≠ v.1 → ∀ b ∈ x s, ¬ G.Adj v ⟨s, b⟩

/-- The weight of a single row. -/
noncomputable def factor (m : (Σ r, L r) → ℝ) (z : R → ℝ) (A : Finset R) (r : R) :
    Option (L r) → ℝ
  | none => if r ∈ A then z r else 1
  | some a => if r ∈ A then m ⟨r, a⟩ else 0

/-- `1` if `u` and `v` are in different rows and in conflict, and `0` otherwise. -/
noncomputable def conflict (G : SimpleGraph (Σ r, L r)) (v u : Σ r, L r) : ℝ :=
  if u.1 ≠ v.1 ∧ G.Adj v u then 1 else 0

variable [Fintype R] [∀ r, Fintype (L r)]

/-- The weighted sum of `f` over the choices in the rows of `A`. -/
noncomputable def total (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ)
    (A : Finset R) (f : (∀ r, Option (L r)) → ℝ) : ℝ :=
  ∑ x, (if Compatible G x then ∏ r, factor m z A r (x r) else 0) * f x

variable {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z : R → ℝ} {A : Finset R}
  {f g : (∀ r, Option (L r)) → ℝ}

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem compatible_update {x : ∀ r, Option (L r)} {j : R} (hx : x j = none) (a : L j) :
    Compatible G (update x j (some a)) ↔ Compatible G x ∧ Free G x ⟨j, a⟩ := by
  constructor
  · intro h
    constructor
    · intro r s hrs b hb c hc
      have hr : r ≠ j := by rintro rfl; simp [hx] at hb
      have hs : s ≠ j := by rintro rfl; simp [hx] at hc
      exact h r s hrs b (by rwa [update_of_ne hr]) c (by rwa [update_of_ne hs])
    · intro s hs b hb
      exact h j s (Ne.symm hs) a (by simp) b (by rwa [update_of_ne hs])
  · rintro ⟨h, h'⟩ r s hrs b hb c hc
    by_cases hr : r = j
    · subst hr
      rw [update_self, Option.mem_some_iff] at hb
      subst hb
      rw [update_of_ne (Ne.symm hrs)] at hc
      exact h' s (Ne.symm hrs) c hc
    · rw [update_of_ne hr] at hb
      by_cases hs : s = j
      · subst hs
        rw [update_self, Option.mem_some_iff] at hc
        subst hc
        exact fun hadj ↦ h' r hrs b hb hadj.symm
      · rw [update_of_ne hs] at hc
        exact h r s hrs b hb c hc

theorem sum_update (j : R) (F : (∀ r, Option (L r)) → ℝ) :
    ∑ x, F x = ∑ x, if x j = none then ∑ o, F (update x j o) else 0 := by
  rw [← sum_filter, ← sum_product' (f := fun x o ↦ F (update x j o))]
  refine sum_nbij' (fun x ↦ (update x j none, x j)) (fun p ↦ update p.1 j p.2) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · rintro ⟨x, o⟩ hx
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hx
    simp [← hx]
  · simp

omit [∀ r, Fintype (L r)] in
theorem prod_factor_update {j : R} {x : ∀ r, Option (L r)} (hx : x j = none)
    (o : Option (L j)) : ∏ r, factor m z A r (update x j o r) =
      factor m z A j o * ∏ r, factor m z (A.erase j) r (x r) := by
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun r ↦ factor m z _ r (x r))
    (mem_univ j), update_self, hx]
  simp only [factor, notMem_erase, ite_false, one_mul]
  congr 1
  refine prod_congr rfl fun r hr ↦ ?_
  have hr' := ne_of_mem_erase hr
  rw [update_of_ne hr']
  cases x r <;> simp [hr']

omit [∀ r, Fintype (L r)] in
theorem prod_factor_eq_zero {r : R} (hr : r ∉ A) {x : ∀ r, Option (L r)} (hx : x r ≠ none) :
    ∏ r, factor m z A r (x r) = 0 := by
  refine prod_eq_zero (mem_univ r) ?_
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hx
  simp [ha, factor, hr]

omit [∀ r, Fintype (L r)] in
theorem prod_factor_nonneg (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) (x : ∀ r, Option (L r)) :
    0 ≤ ∏ r, factor m z A r (x r) := by
  refine prod_nonneg fun r _ ↦ ?_
  cases x r <;> simp only [factor] <;> split_ifs
  exacts [hz r, zero_le_one, hm _, le_rfl]

theorem total_congr (h : ∀ x, (∀ r ∉ A, x r = none) → f x = g x) :
    total G m z A f = total G m z A g := by
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : ∀ r ∉ A, x r = none
  · rw [h x hx]
  · push Not at hx
    obtain ⟨r, hr, hx⟩ := hx
    simp [prod_factor_eq_zero hr hx]

theorem total_mono (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) (h : ∀ x, f x ≤ g x) :
    total G m z A f ≤ total G m z A g := by
  refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) ?_
  split_ifs
  exacts [prod_factor_nonneg hm hz x, le_rfl]

theorem total_nonneg (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) (h : ∀ x, 0 ≤ f x) :
    0 ≤ total G m z A f := by
  simpa [total] using total_mono (G := G) (A := A) (f := fun _ ↦ 0) hm hz h

theorem total_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (F : ι → (∀ r, Option (L r)) → ℝ) :
    total G m z A (fun x ↦ ∑ i ∈ s, c i * F i x) = ∑ i ∈ s, c i * total G m z A (F i) := by
  simp only [total, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun x _ ↦ by ring

theorem total_add (f g : (∀ r, Option (L r)) → ℝ) :
    total G m z A (fun x ↦ f x + g x) = total G m z A f + total G m z A g := by
  simp only [total, mul_add, sum_add_distrib]

theorem total_const_mul (c : ℝ) (f : (∀ r, Option (L r)) → ℝ) :
    total G m z A (fun x ↦ c * f x) = c * total G m z A f := by
  simp only [total, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

/-- Take the choice in the row `j` first. -/
theorem total_eq {j : R} (hj : j ∈ A) (f : (∀ r, Option (L r)) → ℝ) :
    total G m z A f = z j * total G m z (A.erase j) (fun x ↦ f (update x j none)) +
      ∑ a, m ⟨j, a⟩ * total G m z (A.erase j)
        (fun x ↦ if Free G x ⟨j, a⟩ then f (update x j (some a)) else 0) := by
  rw [total, sum_update j]
  simp only [total, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x j = none
  · rw [ite_eq_left hx, Fintype.sum_option]
    congr 1
    · rw [prod_factor_update hx, show update x j none = x by rw [← hx, update_eq_self]]
      simp only [factor, hj, ite_true]
      split_ifs <;> ring
    · refine sum_congr rfl fun a _ ↦ ?_
      rw [prod_factor_update hx, compatible_update hx]
      simp only [show factor m z A j (some a) = m ⟨j, a⟩ from ite_eq_left hj]
      by_cases h1 : Compatible G x <;> by_cases h2 : Free G x ⟨j, a⟩ <;> simp [h1, h2, mul_assoc]
  · rw [ite_eq_right hx]
    simp [prod_factor_eq_zero (notMem_erase j A) hx]

/-- The weighted number of choices in the rows of `A`. -/
noncomputable def count (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ)
    (A : Finset R) : ℝ := total G m z A fun _ ↦ 1

/-- The weight of the choices that are in conflict with the label `v`. -/
noncomputable def blocked (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ)
    (A : Finset R) (v : Σ r, L r) : ℝ := total G m z A fun x ↦ if Free G x v then 0 else 1

theorem total_free (v : Σ r, L r) :
    total G m z A (fun x ↦ if Free G x v then 1 else 0) =
      count G m z A - blocked G m z A v := by
  simp only [total, count, blocked, ← sum_sub_distrib, ← mul_sub]
  exact sum_congr rfl fun x _ ↦ by split_ifs <;> simp

theorem count_eq {j : R} (hj : j ∈ A) : count G m z A = z j * count G m z (A.erase j) +
    ∑ a, m ⟨j, a⟩ * (count G m z (A.erase j) - blocked G m z (A.erase j) ⟨j, a⟩) := by
  rw [count, total_eq hj]
  simp only [total_free, count]

theorem count_empty : count G m z ∅ = 1 := by
  rw [count, total, sum_eq_single fun _ ↦ none]
  · simp [Compatible, factor]
  · intro x _ hx
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hx
    simp [prod_factor_eq_zero (notMem_empty r) hr]
  · simp

theorem blocked_nonneg (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) (v : Σ r, L r) :
    0 ≤ blocked G m z A v :=
  total_nonneg hm hz fun x ↦ by split_ifs <;> norm_num

theorem blocked_le (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) (v : Σ r, L r) :
    blocked G m z A v ≤ count G m z A :=
  total_mono hm hz fun x ↦ by split_ifs <;> norm_num

theorem count_pos (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 < z r) (A : Finset R) : 0 < count G m z A := by
  induction A using Finset.induction_on with
  | empty => simp [count_empty]
  | insert j A hj ih =>
    rw [count_eq (mem_insert_self j A), erase_insert hj]
    exact add_pos_of_pos_of_nonneg (mul_pos (hz j) ih) (sum_nonneg fun a _ ↦
      mul_nonneg (hm _) (sub_nonneg.mpr (blocked_le hm (fun r ↦ (hz r).le) _)))

/-- The indicator of the event that the label `u` is chosen. -/
noncomputable def chosen (u : Σ r, L r) (x : ∀ r, Option (L r)) : ℝ :=
  if x u.1 = some u.2 then 1 else 0

theorem total_chosen_mul {u : Σ r, L r} (hu : u.1 ∈ A) (f : (∀ r, Option (L r)) → ℝ) :
    total G m z A (fun x ↦ chosen u x * f x) = m u * total G m z (A.erase u.1)
      (fun x ↦ if Free G x u then f (update x u.1 (some u.2)) else 0) := by
  obtain ⟨j, a⟩ := u
  rw [total_eq hu, sum_eq_single a]
  · simp [chosen, total]
  · intro b _ hb
    simp [chosen, total, hb]
  · simp

theorem total_chosen {u : Σ r, L r} (hu : u.1 ∈ A) : total G m z A (chosen u) =
    m u * (count G m z (A.erase u.1) - blocked G m z (A.erase u.1) u) := by
  have h := total_chosen_mul (G := G) (m := m) (z := z) hu fun _ ↦ 1
  simpa only [mul_one, total_free] using h

theorem total_chosen_of_notMem {u : Σ r, L r} (hu : u.1 ∉ A) : total G m z A (chosen u) = 0 := by
  rw [total_congr (g := fun _ ↦ 0) fun x hx ↦ by simp [chosen, hx _ hu]]
  simp [total]

theorem total_chosen_le (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) {u : Σ r, L r} (hu : u.1 ∈ A) :
    total G m z A (chosen u) ≤ m u * count G m z (A.erase u.1) := by
  rw [total_chosen hu]
  exact mul_le_mul_of_nonneg_left (by linarith [blocked_nonneg (G := G) (A := A.erase u.1) hm hz u])
    (hm u)

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem conflict_nonneg (v u : Σ r, L r) : 0 ≤ conflict G v u := by
  unfold conflict
  split_ifs <;> norm_num

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem conflict_symm (v u : Σ r, L r) : conflict G v u = conflict G u v := by
  simp only [conflict, G.adj_comm v u, ne_comm (a := u.1)]

/-- The number of chosen labels that are in conflict with `v`. -/
theorem exists_hits (x : ∀ r, Option (L r)) (v : Σ r, L r) :
    ∃ n : ℕ, ∑ u, conflict G v u * chosen u x = n ∧ (Free G x v ↔ n = 0) := by
  refine ⟨#{u | (u.1 ≠ v.1 ∧ G.Adj v u) ∧ x u.1 = some u.2}, ?_, ?_⟩
  · rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    simp only [conflict, chosen, ite_and]
    split_ifs <;> simp
  · rw [card_eq_zero, filter_eq_empty_iff]
    constructor
    · rintro h ⟨s, b⟩ - ⟨⟨h1, h2⟩, h3⟩
      exact h s h1 b h3 h2
    · intro h s hs b hb hadj
      exact h (mem_univ ⟨s, b⟩) ⟨⟨hs, hadj⟩, hb⟩

/-- The mean number of chosen labels in conflict with `v`, in terms of the count. -/
noncomputable def hits (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (z : R → ℝ)
    (A : Finset R) (v : Σ r, L r) : ℝ := ∑ u, conflict G v u * total G m z A (chosen u)

/-- The part of `hits` that counts a second or later label in conflict with `v`. -/
theorem hits_sub_blocked (v : Σ r, L r) : hits G m z A v - blocked G m z A v =
    total G m z A fun x ↦ ∑ u, conflict G v u * chosen u x - if Free G x v then 0 else 1 := by
  rw [hits, ← total_sum, blocked]
  simp only [total, ← sum_sub_distrib, ← mul_sub]

theorem repeated_nonneg (x : ∀ r, Option (L r)) (v : Σ r, L r) :
    0 ≤ ∑ u, conflict G v u * chosen u x - if Free G x v then (0 : ℝ) else 1 := by
  obtain ⟨n, hn, h⟩ := exists_hits (G := G) x v
  rw [hn, h, sub_nonneg]
  split_ifs with h0
  · simp
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0

/-- The union bound. -/
theorem blocked_le_hits (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) (v : Σ r, L r) :
    blocked G m z A v ≤ hits G m z A v := by
  rw [← sub_nonneg, hits_sub_blocked]
  exact total_nonneg hm hz fun x ↦ repeated_nonneg x v

/-- If row `i` takes its free label, the labels counted twice lie in the other rows. -/
theorem mul_repeated_le (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r) {i : R} (hi : i ∈ A)
    (v : Σ r, L r) : z i * (hits G m z (A.erase i) v - blocked G m z (A.erase i) v) ≤
      hits G m z A v - blocked G m z A v := by
  simp only [hits_sub_blocked]
  rw [total_eq hi]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (le_of_eq (total_congr fun x hx ↦ ?_))
    (hz i)) (sum_nonneg fun a _ ↦ mul_nonneg (hm _) (total_nonneg hm hz fun x ↦ ?_))
  · rw [show Function.update x i none = x by rw [← hx i (notMem_erase i A), update_eq_self]]
  · by_cases h : Free G x ⟨i, a⟩
    · simpa only [h, ite_true] using repeated_nonneg _ v
    · simp only [h, ite_false, le_rfl]

end FreeLabel

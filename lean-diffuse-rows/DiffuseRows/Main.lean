module

public import DiffuseRows.Greedy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
import DiffuseRows.Orders
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import NestedHalves

/-!
# Rows whose conflicts are spread over other rows

`R` is the finite set of rows, `L r` the set of labels of row `r`, and `G` a graph on all labels.
Edges inside a row play no role. Every row has `2 * d` labels and every label has at most `d`
neighbours in the other rows. `link G j i` is the largest number of neighbours that a label of row
`j` has in row `i`.
-/

public section

namespace DiffuseRows

open Finset Real
open scoped Classical

/-- The largest number of neighbours of a label of row `j` in row `i`. -/
@[expose] noncomputable def link {R : Type*} {L : R → Type*} (G : SimpleGraph (Σ r, L r))
    (j i : R) : ℕ :=
  ⨆ v : L j, {w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩}.ncard

section Count

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- The average over all orders of the rows, for upper bounds `D j i * d` of the links. -/
private theorem exp_sum_le_card_free (G : SimpleGraph (Σ r, L r)) {d : ℕ} (hd : 0 < d)
    (size : ∀ r, Fintype.card (L r) = 2 * d) {D : R → R → ℝ} (self : ∀ i, D i i = 0)
    (nonneg : ∀ j i, 0 ≤ D j i)
    (links : ∀ j i, j ≠ i → ∀ v, (#{w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩} : ℝ) ≤ D j i * d)
    (lt_two : ∀ i, ∑ j, D j i < 2) :
    (d : ℝ) ^ Fintype.card R * exp (∑ i, (2 * log (4 - 2 * ∑ j, D j i)
        + log (4 - 2 * ∑ j, D j i + ((∑ j, D j i) ^ 2 - ∑ j, D j i ^ 2) / 2)) / 6)
      ≤ #(free G univ) := by
  have hd' : (0 : ℝ) < (d : ℝ) ^ Fintype.card R := by positivity
  have part (A : Finset R) (i : R) : ∑ j ∈ A, D j i < 2 :=
    (sum_le_univ_sum_of_nonneg fun j ↦ nonneg j i).trans_lt (lt_two i)
  have order {α : Type} [LinearOrder α] (ρ : R → α) (hρ : Function.Injective ρ) :
      0 < (#(free G univ) : ℝ) ∧ ∑ i, log (2 - ∑ j with ρ j < ρ i, D j i)
        ≤ log (#(free G univ) / (d : ℝ) ^ Fintype.card R) := by
    have pos (i : R) : 0 < 2 - ∑ j with ρ j < ρ i, D j i := sub_pos.mpr (part _ i)
    have h := prod_le_card_free hρ G hd size nonneg links fun i ↦ (part _ i).le
    have hprod := prod_pos fun i (_ : i ∈ univ) ↦ pos i
    refine ⟨(mul_pos hd' hprod).trans_le h, ?_⟩
    rw [← log_prod fun i _ ↦ (pos i).ne']
    exact log_le_log hprod ((le_div_iff₀' hd').mpr h)
  let N := Fintype.card (R ≃ Fin (Fintype.card R))
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Fintype.equivFin R⟩)
  have upper : ∑ i, ∑ e : R ≃ Fin (Fintype.card R),
      (log (2 - ∑ j with e j < e i, D j i) + log (2 - ∑ j with e i < e j, D j i))
      ≤ N * (2 * log (#(free G univ) / (d : ℝ) ^ Fintype.card R)) := by
    rw [sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun e _ ↦ ?_
    have before : ∑ i, log (2 - ∑ j with e j < e i, D j i)
        ≤ log (#(free G univ) / (d : ℝ) ^ Fintype.card R) := by
      convert (order e e.injective).2
    have after : ∑ i, log (2 - ∑ j with e i < e j, D j i)
        ≤ log (#(free G univ) / (d : ℝ) ^ Fintype.card R) := by
      simpa [Fin.rev_lt_rev] using (order (Fin.rev ∘ e) (Fin.rev_injective.comp e.injective)).2
    rw [sum_add_distrib, two_mul]
    exact add_le_add before after
  have lower := sum_le_sum fun i (_ : i ∈ univ) ↦
    sum_log_ge (f := fun j ↦ D j i) (self i) (fun j ↦ nonneg j i) (lt_two i)
  rw [← mul_sum, ← mul_sum] at lower
  rw [← le_div_iff₀' hd', ← le_log_iff_exp_le
    (div_pos (order (Fintype.equivFin R) (Equiv.injective _)).1 hd'), ← sum_div]
  refine le_of_mul_le_mul_left ?_ hN
  linarith

/-- For numbers in `[0, 1]`, the sum of the products over all pairs is at least the sum minus
one. -/
private theorem sum_sub_one_le {f : R → ℝ} (nonneg : ∀ j, 0 ≤ f j) (le_one : ∀ j, f j ≤ 1) :
    ∑ j, f j - 1 ≤ ((∑ j, f j) ^ 2 - ∑ j, f j ^ 2) / 2 := by
  suffices h : ∀ A : Finset R,
      ∑ j ∈ A, f j - 1 ≤ ((∑ j ∈ A, f j) ^ 2 - ∑ j ∈ A, f j ^ 2) / 2 from h univ
  intro A
  induction A using Finset.induction_on with
  | empty => norm_num
  | insert a A ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have h0 := sum_sq_le_sq_sum_of_nonneg (s := A) fun j _ ↦ nonneg j
    have h1 := nonneg a
    have h2 := le_one a
    rcases le_total (∑ j ∈ A, f j) 1 with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg h1 (sub_nonneg.mpr h)]

private theorem ncard_eq (G : SimpleGraph (Σ r, L r)) :
    {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard = #(free G univ) := by
  rw [← Set.ncard_coe_finset]
  simp [free]

/-- If every row contributes at least `b`, there are at least `d ^ n * exp (n * b)` independent
transversals. -/
private theorem pow_mul_exp_le (G : SimpleGraph (Σ r, L r)) {d : ℕ}
    (size : ∀ r, Fintype.card (L r) = 2 * d) {b c δ : ℝ} (hδ : 0 ≤ δ) (hc : c < 2)
    (links : ∀ j i, j ≠ i → (link G j i : ℝ) ≤ δ * d)
    (sums : ∀ i, ∑ j with j ≠ i, (link G j i : ℝ) ≤ c * d)
    (row : ∀ f : R → ℝ, (∀ j, 0 ≤ f j) → (∀ j, f j ≤ δ) → ∑ j, f j ≤ c →
      6 * b ≤ 2 * log (4 - 2 * ∑ j, f j)
        + log (4 - 2 * ∑ j, f j + ((∑ j, f j) ^ 2 - ∑ j, f j ^ 2) / 2)) :
    (d : ℝ) ^ Fintype.card R * exp (Fintype.card R * b)
      ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  rw [ncard_eq]
  rcases isEmpty_or_nonempty R with hR | hR
  · simp [free]
  rcases d.eq_zero_or_pos with rfl | hd
  · simp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let D (j i : R) : ℝ := if j = i then 0 else link G j i / d
  have nonneg (j i : R) : 0 ≤ D j i := by
    simp only [D]
    split_ifs <;> positivity
  have le (j i : R) : D j i ≤ δ := by
    simp only [D]
    split_ifs with h
    · exact hδ
    · exact (div_le_iff₀ hd').mpr (links j i h)
  have sum_le (i : R) : ∑ j, D j i ≤ c := by
    have h : ∑ j, D j i = (∑ j with j ≠ i, (link G j i : ℝ)) / d := by
      rw [sum_filter, sum_div]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases h : j = i <;> simp [D, h]
    rw [h]
    exact (div_le_iff₀ hd').mpr (sums i)
  refine le_trans ?_ (exp_sum_le_card_free G hd size (D := D) (fun i ↦ by simp [D]) nonneg
    (fun j i hji v ↦ ?_) fun i ↦ (sum_le i).trans_lt hc)
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    rw [← nsmul_eq_mul, ← card_univ]
    refine card_nsmul_le_sum _ _ _ fun i _ ↦ ?_
    linarith [row (fun j ↦ D j i) (fun j ↦ nonneg j i) (fun j ↦ le j i) (sum_le i)]
  · have h : #{w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩} ≤ link G j i := by
      rw [← Set.ncard_coe_finset, coe_filter_univ]
      exact le_ciSup (f := fun v : L j ↦ {w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩}.ncard)
        (Set.finite_range _).bddAbove v
    simp only [D, ite_eq_right hji, div_mul_cancel₀ _ hd'.ne']
    exact_mod_cast h

private theorem link_le (G : SimpleGraph (Σ r, L r)) {d : ℕ}
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) {j i : R} (hji : j ≠ i) :
    link G j i ≤ d := by
  refine ciSup_le' fun v ↦ le_trans ?_ (degree ⟨j, v⟩)
  rw [← Set.ncard_image_of_injective _ (sigma_mk_injective (i := i))]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨hji.symm, hw⟩

/-- Every row has `2 * d` labels, and every label has at most `d` neighbours in the other rows. If
for every row `i` the links from the other rows to row `i` have sum at most `c * d`, `c < 2`, then
there are at least `(d * exp (g c)) ^ n` independent transversals, where
`g c = (log 2 + log (2 - c)) / 3 + log (3 - c) / 6`. -/
theorem pow_mul_exp_le_of_sum_link_le (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) {c : ℝ} (hc : c < 2)
    (sums : ∀ i, ∑ j with j ≠ i, (link G j i : ℝ) ≤ c * d) :
    (d : ℝ) ^ Fintype.card R *
        exp (Fintype.card R * ((log 2 + log (2 - c)) / 3 + log (3 - c) / 6))
      ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  refine pow_mul_exp_le G size zero_le_one hc (fun j i hji ↦ ?_) sums fun f h0 h1 hs ↦ ?_
  · rw [one_mul]
    exact_mod_cast link_le G degree hji
  · have h := sum_sub_one_le h0 h1
    have e1 := log_le_log (by linarith : 0 < 2 * (2 - c))
      (by linarith : 2 * (2 - c) ≤ 4 - 2 * ∑ j, f j)
    have e2 := log_le_log (by linarith : 0 < 3 - c)
      (by linarith : 3 - c ≤ 4 - 2 * ∑ j, f j + ((∑ j, f j) ^ 2 - ∑ j, f j ^ 2) / 2)
    rw [log_mul two_ne_zero (by linarith)] at e1
    linarith

/-- The same with a bound `δ * d`, `δ ≤ 1`, for every single link. -/
theorem pow_mul_exp_le_of_link_le (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, Fintype.card (L r) = 2 * d) {c δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : c < 2)
    (links : ∀ j i, j ≠ i → (link G j i : ℝ) ≤ δ * d)
    (sums : ∀ i, ∑ j with j ≠ i, (link G j i : ℝ) ≤ c * d) :
    (d : ℝ) ^ Fintype.card R *
        exp (Fintype.card R * (log (4 - 2 * c) / 3 + log (4 - 2 * c + c * (c - δ) / 2) / 6))
      ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  refine pow_mul_exp_le G size hδ hc links sums fun f h0 h1 hs ↦ ?_
  have hs0 : 0 ≤ ∑ j, f j := sum_nonneg fun j _ ↦ h0 j
  have hsq : ∑ j, f j ^ 2 ≤ δ * ∑ j, f j := by
    rw [mul_sum]
    exact sum_le_sum fun j _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h1 j) (h0 j)
  have hpos : 0 < 4 - 2 * c + c * (c - δ) / 2 := by
    nlinarith [mul_nonneg (hs0.trans hs) (sub_nonneg.mpr hδ1), sq_nonneg (2 * c - 5)]
  have hmono : 4 - 2 * c + c * (c - δ) / 2
      ≤ 4 - 2 * ∑ j, f j + ((∑ j, f j) ^ 2 - ∑ j, f j ^ 2) / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ 4 + δ - c - ∑ j, f j)]
  have e1 := log_le_log (by linarith : 0 < 4 - 2 * c)
    (by linarith : 4 - 2 * c ≤ 4 - 2 * ∑ j, f j)
  have e2 := log_le_log hpos hmono
  linarith

end Count

section Two

variable {R : Type} [Fintype R] [Nonempty R] {L : R → Type} [∀ r, Fintype (L r)]

/-- At most seven rows are covered by `NestedHalves.nested_halves`; for eight rows or more the bound
`d ^ n * exp (n * b)` suffices if `exp (8 * b) ≥ 2`. -/
private theorem two_mul_pow_le_of_exp (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) {b : ℝ} (hb : log 2 ≤ 8 * b)
    (h : (d : ℝ) ^ Fintype.card R * exp (Fintype.card R * b)
      ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard) :
    2 * d ^ Fintype.card R
      ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  rcases le_or_gt (Fintype.card R) 7 with hR | hR
  · exact NestedHalves.nested_halves G d size degree univ hR (fun _ ↦ ∅) (by simp) (by simp)
  have hR' : (8 : ℝ) ≤ Fintype.card R := by exact_mod_cast hR
  have hb0 : 0 ≤ b := by linarith [log_nonneg one_le_two]
  have h2 : 2 ≤ exp (Fintype.card R * b) :=
    (log_le_iff_le_exp two_pos).mp (hb.trans (mul_le_mul_of_nonneg_right hR' hb0))
  have h3 := (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h
  rw [mul_comm] at h3
  exact_mod_cast h3

/-- **Diffuse rows.** Every row has `2 * d` labels, and every label has at most `d` neighbours in
the other rows. If for every row `i` the links from the other rows to row `i` have sum at most
`1.47 * d`, then there are at least `2 * d ^ n` independent transversals. -/
theorem two_mul_pow_le_of_sum_link_le (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (sums : ∀ i, ∑ j with j ≠ i, (link G j i : ℝ) ≤ 1.47 * d) :
    2 * d ^ Fintype.card R
      ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  refine two_mul_pow_le_of_exp G d size degree ?_
    (pow_mul_exp_le_of_sum_link_le G d size degree (by norm_num) sums)
  have h : log ((2 : ℝ) ^ 6) ≤ log ((2 * (2 - 1.47)) ^ 16 * (3 - 1.47) ^ 8) :=
    log_le_log (by norm_num) (by norm_num)
  rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow, log_pow,
    log_mul (by norm_num) (by norm_num)] at h
  push_cast at h
  linarith

/-- **Diffuse rows with links of at most `d / 2`.** If every link between two rows is at most
`d / 2`, the sum of the links to a row may be `1.5 * d`. -/
theorem two_mul_pow_le_of_link_le_half (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (links : ∀ j i, j ≠ i → 2 * link G j i ≤ d)
    (sums : ∀ i, ∑ j with j ≠ i, (link G j i : ℝ) ≤ 1.5 * d) :
    2 * d ^ Fintype.card R
      ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  refine two_mul_pow_le_of_exp G d size degree ?_
    (pow_mul_exp_le_of_link_le G d size (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (fun j i hji ↦ ?_) sums)
  · have h : log ((2 : ℝ) ^ 6)
        ≤ log ((4 - 2 * 1.5) ^ 16 * (4 - 2 * 1.5 + 1.5 * (1.5 - 1 / 2) / 2) ^ 8) :=
      log_le_log (by norm_num) (by norm_num)
    rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow, log_pow] at h
    push_cast at h
    linarith
  · have h : (2 * link G j i : ℝ) ≤ d := by exact_mod_cast links j i hji
    linarith

end Two

end DiffuseRows

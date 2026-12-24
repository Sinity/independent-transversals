module

public import TwoInequalities.Systems
public import TwoInequalities.Transfer
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# The second inequality

For an array of link masses that satisfies the conditions of the transfer principle, or with links to
at most two rows, the inverses of the matching sums of all rows but one have a sum of at most `1`. The
counts are at least the matching sums, so the second inequality holds for them too.
-/

@[expose] public section

namespace TwoInequalities

open Finset FreeLabel
open scoped Classical

/-- The matching sum without free labels. -/
local notation "μ" => matchingSum fun _ ↦ 2

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {A : Finset R} {x e : R → R → ℝ}

/-- All counts without one row are positive, and the sum of their inverses is at most `1`. -/
def Second (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) : Prop :=
  (∀ r, 0 < count G m 0 (univ.erase r)) ∧ ∑ r, 1 / count G m 0 (univ.erase r) ≤ 1

omit [Fintype R] in
theorem Thin.pos (h : Thin e A) : 0 < μ e A := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · rw [matchingSum_empty]
    exact one_pos
  · exact two_pos.trans_le (h.good hA).two_le

theorem Thin.sum_le (h : Thin e univ) :
    ∑ r, 1 / μ e (univ.erase r) ≤ 1 := by
  cases isEmpty_or_nonempty R
  · simp
  · exact (h.good univ_nonempty).sum_le

/-- Cauchy and Schwarz: the second inequality as a family of linear inequalities. -/
theorem sq_sum_le {f : R → ℝ} (hf : ∀ r, 0 < f r) (h : ∑ r, 1 / f r ≤ 1) (q : R → ℝ) :
    (∑ r, q r) ^ 2 ≤ ∑ r, q r ^ 2 * f r := by
  have h1 := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := q) (f := fun r ↦ q r ^ 2 * f r)
    (g := fun r ↦ 1 / f r) (fun r _ ↦ mul_nonneg (sq_nonneg _) (hf r).le)
    (fun r _ ↦ (one_div_pos.mpr (hf r)).le) fun r _ ↦ by
      rw [mul_one_div, mul_div_cancel_right₀ _ (hf r).ne']
  exact h1.trans (mul_le_of_le_one_right
    (sum_nonneg fun r _ ↦ mul_nonneg (sq_nonneg _) (hf r).le) h)

theorem sum_one_div_le {f : R → ℝ} (h : ∀ q : R → ℝ, (∑ r, q r) ^ 2 ≤ ∑ r, q r ^ 2 * f r) :
    (∀ r, 0 < f r) ∧ ∑ r, 1 / f r ≤ 1 := by
  have hf : ∀ r, 0 < f r := by
    intro r
    have := h fun s ↦ if s = r then 1 else 0
    simp only [sum_ite_eq', mem_univ, ite_true, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, ite_mul, one_mul, zero_mul] at this
    linarith
  refine ⟨hf, ?_⟩
  have h1 := h fun r ↦ 1 / f r
  have h2 : ∑ r, (1 / f r) ^ 2 * f r = ∑ r, 1 / f r := sum_congr rfl fun r _ ↦ by
    have := (hf r).ne'
    field_simp
  rw [h2] at h1
  by_contra! h3
  nlinarith

theorem card_sq_le_sum (h : Second G m) :
    (Fintype.card R : ℝ) ^ 2 ≤ ∑ r, count G m 0 (univ.erase r) := by
  simpa using sq_sum_le h.1 h.2 fun _ ↦ 1

theorem combination_erase (e : R → R → ℝ) (q : R → ℝ) :
    combination (fun A ↦ ∑ r, if A = univ.erase r then q r else 0) e =
      ∑ r, q r * μ e (univ.erase r) := by
  simp only [combination, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- **The conditions of the transfer principle**: all matching sums are positive. -/
theorem State.pos (h : State x e) (A : Finset R) : 0 < μ e A := by
  obtain ⟨e', thin, h⟩ := h.exists_thin fun B ↦ if B = A then 1 else 0
  simp only [combination, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at h
  exact (thin.mono (subset_univ A)).pos.trans_le h

theorem State.two_le [Nonempty R] (h : State x e) : 2 ≤ μ e univ := by
  obtain ⟨e', thin, h⟩ := h.exists_thin fun B ↦ if B = univ then 1 else 0
  simp only [combination, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at h
  exact (thin.good univ_nonempty).two_le.trans h

theorem State.sum_le (h : State x e) : ∑ r, 1 / μ e (univ.erase r) ≤ 1 := by
  refine (sum_one_div_le fun q ↦ ?_).2
  obtain ⟨e', thin, h⟩ := h.exists_thin fun A ↦ ∑ r, if A = univ.erase r then q r ^ 2 else 0
  rw [combination_erase, combination_erase] at h
  exact (sq_sum_le (fun r ↦ (thin.mono (erase_subset r univ)).pos) thin.sum_le q).trans h

/-! ### Systems -/

theorem le_count_of_pos (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (pos : ∀ B, 0 < μ (link G m) B) (A : Finset R) : μ (link G m) A ≤ count G m 0 A := by
  rw [← matchingSum_zero]
  exact matchingSum_le_count hm (fun _ ↦ le_rfl) rows fun B _ ↦ by
    rw [matchingSum_zero]
    exact pos B

theorem second_of_pos (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (pos : ∀ B, 0 < μ (link G m) B) (sum : ∑ r, 1 / μ (link G m) (univ.erase r) ≤ 1) :
    Second G m :=
  ⟨fun _ ↦ (pos _).trans_le (le_count_of_pos hm rows pos _), (sum_le_sum fun r _ ↦
    one_div_le_one_div_of_le (pos _) (le_count_of_pos hm rows pos (univ.erase r))).trans sum⟩

theorem thin_link (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) (two : ∀ b, #{c | link G m b c ≠ 0} ≤ 2) :
    Thin (link G m) univ where
  symm := link_symm
  nonneg := link_nonneg hm
  mass b _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun c _ _ ↦ link_nonneg hm b c).trans (sum_link_le hm rows load b)
  few b _ := (card_le_card (filter_subset_filter _ (subset_univ _))).trans (two b)

/-- **Rows linked to at most two others.** -/
theorem second_of_two_rows (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) (two : ∀ b, #{c | link G m b c ≠ 0} ≤ 2) :
    Second G m :=
  have thin := thin_link hm rows load two
  second_of_pos hm rows (fun B ↦ (thin.mono (subset_univ B)).pos) thin.sum_le

/-- **Systems whose link masses satisfy the conditions of the transfer principle.** -/
theorem second_of_state (hm : ∀ v, 0 ≤ m v) (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (h : State x (link G m)) : Second G m :=
  second_of_pos hm rows h.pos h.sum_le

theorem two_le_count_of_state [Nonempty R] (hm : ∀ v, 0 ≤ m v)
    (rows : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (h : State x (link G m)) : 2 ≤ count G m 0 univ :=
  h.two_le.trans (le_count_of_pos hm rows h.pos univ)

end TwoInequalities

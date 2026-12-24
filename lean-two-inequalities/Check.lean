module

public import Definitions
public import Mathlib.Analysis.Real.Sqrt
public import TwoInequalities

/-!
# The two inequalities

The definitions are in `Definitions.lean`. The numbers are those of the paper "Two inequalities for
counting independent transversals".

* Theorem 1.1: `two_le_of_both`, `le_count_of_free_row` (for one system in which the row `r₀` is the
  added row) and `le_count_of_second` (if all systems satisfy the second inequality).
* Corollary 1.2: `pow_lt_transversalCount` and `two_mul_pow_le_transversalCount`.
* Theorem 3.1: `two_partner_rows`.
* Theorem 4.1: `one_partner_row`.
* Theorem 6.10, the second inequality: `small_links` and `small_links_of_sqrt`.
-/

@[expose] public section

open Finset
open scoped Classical

/-! ### The definitions of the proofs -/

section Translation

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

theorem count_eq_count (z : R → ℝ) (A : Finset R) : count G m z A = FreeLabel.count G m z A := by
  rw [FreeLabel.count, FreeLabel.total, count, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  have h1 : IsChoice G A x ↔ (∀ r ∉ A, x r = none) ∧ FreeLabel.Compatible G x :=
    and_congr_right fun _ ↦
      ⟨fun h r s hrs a ha b hb ↦ h r s hrs a b ha hb, fun h r s hrs a b ha hb ↦ h r s hrs a ha b hb⟩
  rw [mul_one]
  by_cases hx : ∀ r ∉ A, x r = none
  · have h2 : ∏ r, FreeLabel.factor m z A r (x r) = weight m z A x := by
      rw [weight, ← prod_subset (subset_univ A) fun r _ hr ↦ by
        rw [hx r hr, FreeLabel.factor, ite_eq_right hr]]
      refine prod_congr rfl fun r hr ↦ ?_
      cases x r <;> simp [FreeLabel.factor, hr]
    rw [h2]
    exact if_congr (h1.trans (and_iff_right hx)) rfl rfl
  · rw [ite_eq_right fun h ↦ hx (h1.mp h).1]
    push Not at hx
    obtain ⟨r, hr, hx⟩ := hx
    simp [FreeLabel.prod_factor_eq_zero hr hx]

theorem second_iff : SecondInequality G m ↔ TwoInequalities.Second G m := by
  simp only [SecondInequality, TwoInequalities.Second, count_eq_count]

theorem sum_conflict (v : Σ r, L r) : ∑ u, FreeLabel.conflict G v u * m u =
    ∑ u with u.1 ≠ v.1 ∧ G.Adj v u, m u := by
  simp only [FreeLabel.conflict, ite_mul, one_mul, zero_mul, sum_filter]

theorem IsSystem.load (hG : IsSystem G m) (v : Σ r, L r) :
    ∑ u, FreeLabel.conflict G v u * m u ≤ 1 :=
  (sum_conflict v).trans_le (hG.conflicts v)

omit [Fintype R] in
theorem linkMass_eq_link (b c : R) : linkMass G m b c = TwoInequalities.link G m b c := by
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_filter]
  refine sum_congr rfl fun a' _ ↦ ?_
  simp only [FreeLabel.conflict, ne_comm (a := c)]
  split_ifs <;> simp

theorem isSystem_addRow {n : ℕ} {L : Fin n → Type} [∀ r, Fintype (L r)]
    {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} (hG : IsSystem G m) :
    IsSystem (TwoInequalities.addGraph G) (TwoInequalities.addMass m) :=
  ⟨TwoInequalities.addMass_nonneg m hG.nonneg, TwoInequalities.sum_addMass m hG.rows,
    fun v ↦ (sum_conflict v).symm.trans_le (TwoInequalities.load_addGraph G m hG.load v)⟩

theorem isSystem_rowsOf {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, degree G v ≤ d) : IsSystem (TwoInequalities.rowsOf G) fun _ ↦ 1 / d :=
  ⟨fun _ ↦ by positivity, fun _ ↦ TwoInequalities.sum_mass hd,
    fun v ↦ (sum_conflict v).symm.trans_le (TwoInequalities.load_rowsOf G hd hdeg v)⟩

end Translation

section Theorems

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]

/-- Theorem 1.1 (a). -/
theorem two_le_of_both (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (first : FirstInequality G m) (second : SecondInequality G m) : 2 ≤ count G m 0 univ := by
  rw [count_eq_count]
  refine TwoInequalities.two_le_count_of_both ?_ (second_iff.mp second)
  simpa only [FirstInequality, count_eq_count] using first

/-- Theorem 1.1 (b). The row `r₀` has no conflicts, and the other rows are the given system. -/
theorem le_count_of_free_row (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (hG : IsSystem G m) (r₀ : R) (free : ∀ a, ∀ v : Σ r, L r, v.1 ≠ r₀ → ¬ G.Adj ⟨r₀, a⟩ v)
    (old : ∃ r, r ≠ r₀) (second : SecondInequality G m) :
    1 < count G m 0 (univ.erase r₀) ∧
      2 / (2 - ∑ r ∈ univ.erase r₀, 1 / count G m 0 ((univ.erase r₀).erase r)) ≤
        count G m 0 (univ.erase r₀) := by
  simpa only [count_eq_count] using
    TwoInequalities.le_count_of_free_row hG.rows free old (second_iff.mp second)

/-- Theorem 1.1 (b), if all systems satisfy the second inequality. -/
theorem le_count_of_second (second : SecondForAll) {n : ℕ} (hn : 1 ≤ n) (L : Fin n → Type)
    [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m) :
    1 < count G m 0 univ ∧
      2 / (2 - ∑ r, 1 / count G m 0 (univ.erase r)) ≤ count G m 0 univ := by
  simpa only [count_eq_count] using TwoInequalities.le_count_of_addRow G m hn hG.rows
    (second_iff.mp (second _ _ _ _ (isSystem_addRow hG)))

/-- Corollary 1.2, from the second inequality. -/
theorem pow_lt_transversalCount (second : SecondForAll) {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2 * d))) (hdeg : ∀ v, degree G v ≤ d) :
    d ^ n < transversalCount n d G := by
  have h := (le_count_of_second second hn _ _ _ (isSystem_rowsOf hd G hdeg)).1
  rw [count_eq_count] at h
  have h1 := TwoInequalities.card_eq_mul_count G hd
  have h2 : (0 : ℝ) < d ^ n := by positivity
  have h3 : (d ^ n : ℝ) < transversalCount n d G := by
    rw [transversalCount, h1]
    exact lt_mul_of_one_lt_right h2 h
  exact_mod_cast h3

/-- Corollary 1.2, from both inequalities. -/
theorem two_mul_pow_le_transversalCount (first : FirstForAll) (second : SecondForAll) {n d : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, degree G v ≤ d) : 2 * d ^ n ≤ transversalCount n d G := by
  have hG := isSystem_rowsOf hd G hdeg
  have h := two_le_of_both _ _ (first _ _ _ _ hn hG) (second _ _ _ _ hG)
  rw [count_eq_count] at h
  have h1 := TwoInequalities.card_eq_mul_count G hd
  have h2 : (0 : ℝ) < d ^ n := by positivity
  have h3 : (2 * d ^ n : ℝ) ≤ transversalCount n d G := by
    rw [transversalCount, h1, mul_comm]
    exact mul_le_mul_of_nonneg_left h h2.le
  exact_mod_cast h3

/-- Theorem 3.1. Every row is linked to at most two others. -/
theorem two_partner_rows (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (two : ∀ r, {s | (rowGraph G).Adj r s}.ncard ≤ 2) : SecondInequality G m := by
  refine second_iff.mpr (TwoInequalities.second_of_two_rows hG.nonneg hG.rows hG.load fun b ↦ ?_)
  refine le_trans ?_ (two b)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun c hc ↦ ?_) (Set.toFinite _)
  obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.mp hc).2
  obtain ⟨a', -, ha'⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨h1, h2⟩ := TwoInequalities.adj_of_conflict_ne_zero (left_ne_zero_of_mul
    (right_ne_zero_of_mul ha'))
  change (rowGraph G).Adj b c
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h1.symm, Or.inl ⟨a, a', h2⟩⟩

/-- Theorem 4.1. Every label has all its partners in one other row. -/
theorem one_partner_row (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (one : ∀ u v w, G.Adj u v → G.Adj u w → v.1 ≠ u.1 → w.1 ≠ u.1 → v.1 = w.1) :
    SecondInequality G m ∧
      (Fintype.card R : ℝ) ^ 2 ≤ ∑ r, count G m 0 (univ.erase r) ∧
      (Nonempty R → 2 ≤ count G m 0 univ) := by
  have state := TwoInequalities.state_of_onePartnerRow one hG.nonneg hG.rows hG.load
  have h := TwoInequalities.second_of_state hG.nonneg hG.rows state
  simp only [count_eq_count]
  exact ⟨second_iff.mpr h, TwoInequalities.card_sq_le_sum h, fun _ ↦
    TwoInequalities.two_le_count_of_state hG.nonneg hG.rows state⟩

/-- Theorem 6.10, the second inequality, and the count. -/
theorem small_links (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (x : R → R → ℝ) (nonneg : ∀ b c, b ≠ c → 0 ≤ x b c)
    (rows : ∀ b, ∑ c ∈ univ.erase b, x b c ≤ 2)
    (links : ∀ b c, b ≠ c → linkMass G m b c ≤ min (x b c * x c b) (min (x b c) (x c b))) :
    SecondInequality G m ∧ (Nonempty R → 2 ≤ count G m 0 univ) := by
  have h : TwoInequalities.State (fun b c ↦ if b = c then 0 else x b c)
      (TwoInequalities.link G m) := by
    simp only [linkMass_eq_link] at links
    refine ⟨TwoInequalities.link_symm, TwoInequalities.link_nonneg hG.nonneg, fun b c ↦ ?_,
      fun b ↦ ite_eq_left rfl, fun b ↦ ?_, fun b c ↦ ?_, fun b c ↦ ?_⟩
    · split_ifs with hbc
      exacts [le_rfl, nonneg b c hbc]
    · refine le_trans (le_of_eq ?_) (rows b)
      rw [← add_sum_erase _ _ (mem_univ b), ite_eq_left rfl, zero_add]
      exact sum_congr rfl fun c hc ↦ ite_eq_right (ne_of_mem_erase hc).symm
    · split_ifs with hbc
      · simp [TwoInequalities.link, FreeLabel.conflict, hbc]
      · exact (links b c hbc).trans ((min_le_right _ _).trans (min_le_left _ _))
    · split_ifs with hbc hcb hcb
      · simp [TwoInequalities.link, FreeLabel.conflict, hbc]
      · exact absurd hbc.symm hcb
      · exact absurd hcb.symm hbc
      · exact (links b c hbc).trans (min_le_left _ _)
  rw [count_eq_count]
  exact ⟨second_iff.mpr (TwoInequalities.second_of_state hG.nonneg hG.rows h), fun _ ↦
    TwoInequalities.two_le_count_of_state hG.nonneg hG.rows h⟩

/-- Theorem 6.10, the simple condition. -/
theorem small_links_of_sqrt (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (rows : ∀ b, ∑ c, max (linkMass G m b c) (√(linkMass G m b c)) ≤ 2) :
    SecondInequality G m ∧ (Nonempty R → 2 ≤ count G m 0 univ) := by
  have h0 : ∀ b c, 0 ≤ linkMass G m b c := fun b c ↦ by
    rw [linkMass_eq_link]
    exact TwoInequalities.link_nonneg hG.nonneg b c
  have symm : ∀ b c, linkMass G m b c = linkMass G m c b := fun b c ↦ by
    rw [linkMass_eq_link, linkMass_eq_link, TwoInequalities.link_symm]
  refine small_links G m hG (fun b c ↦ max (linkMass G m b c) (√(linkMass G m b c)))
    (fun b c _ ↦ le_max_of_le_left (h0 b c)) (fun b ↦ ?_) fun b c _ ↦ ?_
  · exact (sum_le_sum_of_subset_of_nonneg (erase_subset b univ)
      fun c _ _ ↦ le_max_of_le_left (h0 b c)).trans (rows b)
  · rw [symm c b]
    refine le_min ?_ (le_min (le_max_left _ _) (le_max_left _ _))
    refine (Real.mul_self_sqrt (h0 b c)).symm.trans_le ?_
    exact mul_self_le_mul_self (Real.sqrt_nonneg _) (le_max_right _ _)

end Theorems

#print axioms two_le_of_both
#print axioms le_count_of_free_row
#print axioms le_count_of_second
#print axioms pow_lt_transversalCount
#print axioms two_mul_pow_le_transversalCount
#print axioms two_partner_rows
#print axioms one_partner_row
#print axioms small_links
#print axioms small_links_of_sqrt

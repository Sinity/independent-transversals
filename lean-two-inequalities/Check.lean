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
* Theorem 2.1: `at_most_four_rows`, with equality in `equality_one_or_two_rows`,
  `equality_three_rows`, `equality_four_rows` and `links_for_equality`.
* Theorem 2.2: `first_of_forest`, `first_of_three_rows` and `first_of_two_labels`.
* Theorem 3.1: `two_partner_rows`.
* Theorem 4.1: `one_partner_row`.
* Theorem 4.4: `first_of_one_partner_row`.
* Theorem 5.1: `small_parts`.
* Lemma 5.2: `count_avoiding`.
* Theorem 5.3: `forest_of_five_rows`.
* Theorem 6.10, the second inequality: `small_links` and `small_links_of_sqrt`. The condition with
  square roots gives (6.10) by `exists_of_sqrt`. The part with free labels is in `CheckSmallLinks.lean`.
-/

@[expose] public section

open Finset
open scoped Classical

/-! ### The definitions of the proofs -/

section Translation

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

theorem total_eq_sum (z : R → ℝ) (A : Finset R) (f : (∀ r, Option (L r)) → ℝ) :
    FreeLabel.total G m z A f = ∑ x with IsChoice G A x, weight m z A x * f x := by
  rw [FreeLabel.total, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  have h1 : IsChoice G A x ↔ (∀ r ∉ A, x r = none) ∧ FreeLabel.Compatible G x :=
    and_congr_right fun _ ↦
      ⟨fun h r s hrs a ha b hb ↦ h r s hrs a b ha hb, fun h r s hrs a b ha hb ↦ h r s hrs a ha b hb⟩
  by_cases hx : ∀ r ∉ A, x r = none
  · have h2 : ∏ r, FreeLabel.factor m z A r (x r) = weight m z A x := by
      rw [weight, ← prod_subset (subset_univ A) fun r _ hr ↦ by
        rw [hx r hr, FreeLabel.factor, ite_eq_right hr]]
      refine prod_congr rfl fun r hr ↦ ?_
      cases x r <;> simp [FreeLabel.factor, hr]
    rw [h2, ite_mul, zero_mul]
    exact if_congr (h1.trans (and_iff_right hx)).symm rfl rfl
  · rw [ite_eq_right fun h ↦ hx (h1.mp h).1]
    push Not at hx
    obtain ⟨r, hr, hx⟩ := hx
    simp [FreeLabel.prod_factor_eq_zero hr hx]

theorem count_eq_count (z : R → ℝ) (A : Finset R) : count G m z A = FreeLabel.count G m z A := by
  simp only [FreeLabel.count, total_eq_sum, mul_one, count]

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

theorem first_iff : FirstInequality G m ↔ TwoInequalities.First G m := by
  simp only [FirstInequality, TwoInequalities.First, count_eq_count]

omit [Fintype R] in
theorem linkMass_eq : linkMass G m = TwoInequalities.link G m := by
  ext b c
  exact linkMass_eq_link b c

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem links_rowGraph : TwoInequalities.Links G (rowGraph G) := fun u v hadj hne ↦
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ⟨u.2, v.2, hadj⟩⟩

theorem card_links_le {k : ℕ} (h : ∀ r, {s | (rowGraph G).Adj r s}.ncard ≤ k) (b : R) :
    #{c | TwoInequalities.link G m b c ≠ 0} ≤ k := by
  refine le_trans ?_ (h b)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun c hc ↦ ?_) (Set.toFinite _)
  obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.mp hc).2
  obtain ⟨a', -, ha'⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨h1, h2⟩ := TwoInequalities.adj_of_conflict_ne_zero (left_ne_zero_of_mul
    (right_ne_zero_of_mul ha'))
  exact links_rowGraph _ _ h2 h1.symm

/-- The condition (6.10). -/
theorem state_of_links (hG : IsSystem G m) {x : R → R → ℝ} (nonneg : ∀ b c, b ≠ c → 0 ≤ x b c)
    (rows : ∀ b, ∑ c ∈ univ.erase b, x b c ≤ 2)
    (links : ∀ b c, b ≠ c → linkMass G m b c ≤ min (x b c * x c b) (min (x b c) (x c b))) :
    TwoInequalities.State (fun b c ↦ if b = c then 0 else x b c) (TwoInequalities.link G m) := by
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

/-- Theorem 2.1. -/
theorem at_most_four_rows (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (four : Fintype.card R ≤ 4) : SecondInequality G m := by
  rw [second_iff]
  rcases four.lt_or_eq with h | h
  · exact TwoInequalities.second_of_card_le_three (Nat.le_of_lt_succ h) hG.nonneg hG.rows hG.load
  · exact TwoInequalities.second_of_card_eq_four h hG.nonneg hG.rows hG.load

/-- Theorem 2.1, equality for one or two rows. -/
theorem equality_one_or_two_rows [Nonempty R] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (hG : IsSystem G m) (two : Fintype.card R ≤ 2) :
    ∑ r, 1 / count G m 0 (univ.erase r) = 1 := by
  simpa only [count_eq_count] using TwoInequalities.sum_eq_one_of_card_le_two two hG.rows

/-- Theorem 2.1, equality for three rows: the link masses are `1, 1, 1` or `2, 0, 0`. -/
theorem equality_three_rows (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (three : Fintype.card R = 3) : ∑ r, 1 / count G m 0 (univ.erase r) = 1 ↔
      (∀ b c, b ≠ c → linkMass G m b c = 1) ∨ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        linkMass G m a b = 2 ∧ linkMass G m a c = 0 ∧ linkMass G m b c = 0 := by
  simpa only [count_eq_count, linkMass_eq] using
    TwoInequalities.sum_eq_one_iff_of_card_eq_three three hG.nonneg hG.rows hG.load

/-- Theorem 2.1, equality for four rows: no label of positive mass has partners of positive mass in
two rows, and the sums of the link masses are `2, 2, 2, 2` or `0, 2, 2, 2`. -/
theorem equality_four_rows (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (four : Fintype.card R = 4) : ∑ r, 1 / count G m 0 (univ.erase r) = 1 ↔
      (∀ u v w, 0 < m u → 0 < m v → 0 < m w → G.Adj u v → G.Adj u w → v.1 ≠ u.1 → w.1 ≠ u.1 →
        v.1 = w.1) ∧
      ∃ r, (∑ c, linkMass G m r c = 0 ∨ ∑ c, linkMass G m r c = 2) ∧
        ∀ b, b ≠ r → ∑ c, linkMass G m b c = 2 := by
  have h := TwoInequalities.sum_eq_one_iff_of_card_eq_four four hG.nonneg hG.rows hG.load
  simp only [count_eq_count, linkMass_eq]
  refine h.trans (and_congr_left' ⟨fun h u v w hu hv hw huv huw ↦
    h u v w ⟨huv, hu.ne', hv.ne'⟩ ⟨huw, hu.ne', hw.ne'⟩, fun h u v w huv huw ↦ ?_⟩)
  exact h u v w ((hG.nonneg u).lt_of_ne' huv.2.1) ((hG.nonneg v).lt_of_ne' huv.2.2)
    ((hG.nonneg w).lt_of_ne' huw.2.2) huv.1 huw.1

/-- Theorem 2.1, the systems with equality for four rows: every link mass is `0`, `1` or `2`, and if
it is `1`, the labels of the two rows with partners in the other row are completely in conflict. So
the rows are a ring of four, two pairs with link mass `2`, or a ring of three and a row without
conflicts. -/
theorem links_for_equality (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (four : Fintype.card R = 4) (equality : ∑ r, 1 / count G m 0 (univ.erase r) = 1) (b c : R) :
    (linkMass G m b c = 0 ∨ linkMass G m b c = 1 ∨ linkMass G m b c = 2) ∧
      (linkMass G m b c = 1 → ∀ a a', 0 < m ⟨b, a⟩ → 0 < m ⟨c, a'⟩ →
        (∃ y, 0 < m ⟨c, y⟩ ∧ G.Adj ⟨b, a⟩ ⟨c, y⟩) → (∃ x, 0 < m ⟨b, x⟩ ∧ G.Adj ⟨b, x⟩ ⟨c, a'⟩) →
          G.Adj ⟨b, a⟩ ⟨c, a'⟩) := by
  simp only [count_eq_count] at equality
  obtain ⟨one, r, hr, h⟩ := (TwoInequalities.sum_eq_one_iff_of_card_eq_four four hG.nonneg hG.rows
    hG.load).mp equality
  have h1 := TwoInequalities.links_of_equality one hG.nonneg hG.rows hG.load (fun d ↦ by
    by_cases hd : d = r
    exacts [hd ▸ hr, Or.inr (h d hd)]) b c
  rw [linkMass_eq]
  refine ⟨h1.1, fun h2 a a' ha ha' ⟨y, hy, hay⟩ ⟨x, hx, hxa⟩ ↦ ?_⟩
  exact h1.2 h2 a a' x y ⟨hay, ha.ne', hy.ne'⟩ ⟨hxa, hx.ne', ha'.ne'⟩

/-- Theorem 2.2 (a). -/
theorem first_of_forest [Nonempty R] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (hG : IsSystem G m) (forest : (rowGraph G).IsAcyclic) : FirstInequality G m :=
  first_iff.mpr (TwoInequalities.first_of_forest forest links_rowGraph hG.nonneg hG.rows hG.load)

/-- Theorem 2.2 (b). -/
theorem first_of_three_rows [Nonempty R] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (hG : IsSystem G m) (three : Fintype.card R ≤ 3) : FirstInequality G m :=
  first_iff.mpr (TwoInequalities.first_of_card_le_three three hG.nonneg hG.rows hG.load)

/-- Theorem 2.2 (c). Two labels of mass 1 in every row. -/
theorem first_of_two_labels [Nonempty R] (G : SimpleGraph (Σ r, L r))
    (hG : IsSystem G fun _ ↦ 1) (two : ∀ r, Fintype.card (L r) = 2) :
    FirstInequality G fun _ ↦ 1 :=
  first_iff.mpr (TwoInequalities.first_of_two_labels (fun _ ↦ rfl) two hG.load)

/-- Theorem 3.1. Every row is linked to at most two others. -/
theorem two_partner_rows (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (two : ∀ r, {s | (rowGraph G).Adj r s}.ncard ≤ 2) : SecondInequality G m := by
  exact second_iff.mpr (TwoInequalities.second_of_two_rows hG.nonneg hG.rows hG.load
    (card_links_le two))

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

/-- Theorem 4.4. -/
theorem first_of_one_partner_row [Nonempty R] (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (hG : IsSystem G m)
    (one : ∀ u v w, G.Adj u v → G.Adj u w → v.1 ≠ u.1 → w.1 ≠ u.1 → v.1 = w.1)
    (two : ∀ r, {s | (rowGraph G).Adj r s}.ncard ≤ 2) : FirstInequality G m :=
  first_iff.mpr (TwoInequalities.first_of_onePartnerRow one hG.nonneg hG.rows hG.load
    (card_links_le two))

/-- Theorem 5.1. The bound for the count holds for every set of rows. -/
theorem small_parts (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (forest : (rowGraph G).IsAcyclic)
    (small : ∀ b c, b ≠ c → ∑ a with ∃ a', G.Adj ⟨b, a⟩ ⟨c, a'⟩, m ⟨b, a⟩ ≤ 1) :
    SecondInequality G m ∧ ∀ A : Finset R, (#A : ℝ) + 1 ≤ count G m 0 A := by
  have h : ∀ b c, TwoInequalities.part G m b c ≤ 1 := fun b c ↦ by
    by_cases hbc : c = b
    · simp [TwoInequalities.part, hbc]
    · refine le_trans (le_of_eq ?_) (small b c (Ne.symm hbc))
      simp only [TwoInequalities.part, sum_filter, ne_eq, hbc, not_false_eq_true, true_and]
  simp only [count_eq_count]
  exact ⟨second_iff.mpr (TwoInequalities.second_of_small_parts forest links_rowGraph hG.nonneg
    hG.rows hG.load h), TwoInequalities.card_add_one_le_count forest links_rowGraph hG.nonneg
      hG.rows hG.load h⟩

/-- Lemma 5.2, for every set `A` of rows: the choices that avoid the labels `K` of row `r`. -/
theorem count_avoiding (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (forest : (rowGraph G).IsAcyclic) {A : Finset R} {r : R} (hr : r ∈ A) (K : Finset (L r)) :
    2 - ∑ a ∈ K, m ⟨r, a⟩ ≤
      ∑ x with IsChoice G A x ∧ ∀ a ∈ K, x r ≠ some a, weight m 0 A x := by
  refine (TwoInequalities.le_total_avoid forest links_rowGraph hG.nonneg hG.rows hG.load hr
    K).trans_eq ?_
  rw [← filter_filter, sum_filter, total_eq_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : ∃ a ∈ K, x r = some a
  · rw [ite_eq_left h, mul_zero, ite_eq_right fun h' ↦ h.elim fun a ha ↦ h' a ha.1 ha.2]
  · rw [ite_eq_right h, mul_one, ite_eq_left fun a ha h' ↦ h ⟨a, ha, h'⟩]

/-- Theorem 5.3. -/
theorem forest_of_five_rows (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (forest : (rowGraph G).IsAcyclic) (five : Fintype.card R ≤ 5) : SecondInequality G m :=
  second_iff.mpr (TwoInequalities.second_of_forest_of_card_le_five five forest links_rowGraph
    hG.nonneg hG.rows hG.load)

/-- Theorem 6.10, the second inequality, and the count. -/
theorem small_links (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (x : R → R → ℝ) (nonneg : ∀ b c, b ≠ c → 0 ≤ x b c)
    (rows : ∀ b, ∑ c ∈ univ.erase b, x b c ≤ 2)
    (links : ∀ b c, b ≠ c → linkMass G m b c ≤ min (x b c * x c b) (min (x b c) (x c b))) :
    SecondInequality G m ∧ (Nonempty R → 2 ≤ count G m 0 univ) := by
  have h := state_of_links hG nonneg rows links
  rw [count_eq_count]
  exact ⟨second_iff.mpr (TwoInequalities.second_of_state hG.nonneg hG.rows h), fun _ ↦
    TwoInequalities.two_le_count_of_state hG.nonneg hG.rows h⟩

/-- The simple condition in Theorem 6.10 gives numbers `x` for the condition (6.10). -/
theorem exists_of_sqrt (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (rows : ∀ b, ∑ c, max (linkMass G m b c) (√(linkMass G m b c)) ≤ 2) :
    ∃ x : R → R → ℝ, (∀ b c, b ≠ c → 0 ≤ x b c) ∧ (∀ b, ∑ c ∈ univ.erase b, x b c ≤ 2) ∧
      ∀ b c, b ≠ c → linkMass G m b c ≤ min (x b c * x c b) (min (x b c) (x c b)) := by
  have h0 : ∀ b c, 0 ≤ linkMass G m b c := fun b c ↦ by
    rw [linkMass_eq_link]
    exact TwoInequalities.link_nonneg hG.nonneg b c
  have symm : ∀ b c, linkMass G m b c = linkMass G m c b := fun b c ↦ by
    rw [linkMass_eq_link, linkMass_eq_link, TwoInequalities.link_symm]
  refine ⟨fun b c ↦ max (linkMass G m b c) (√(linkMass G m b c)),
    fun b c _ ↦ le_max_of_le_left (h0 b c), fun b ↦ ?_, fun b c _ ↦ ?_⟩
  · exact (sum_le_sum_of_subset_of_nonneg (erase_subset b univ)
      fun c _ _ ↦ le_max_of_le_left (h0 b c)).trans (rows b)
  · beta_reduce
    rw [symm c b]
    refine le_min ?_ (le_min (le_max_left _ _) (le_max_left _ _))
    refine (Real.mul_self_sqrt (h0 b c)).symm.trans_le ?_
    exact mul_self_le_mul_self (Real.sqrt_nonneg _) (le_max_right _ _)

/-- Theorem 6.10, the second inequality under the simple condition. -/
theorem small_links_of_sqrt (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (rows : ∀ b, ∑ c, max (linkMass G m b c) (√(linkMass G m b c)) ≤ 2) :
    SecondInequality G m ∧ (Nonempty R → 2 ≤ count G m 0 univ) := by
  obtain ⟨x, h1, h2, h3⟩ := exists_of_sqrt G m hG rows
  exact small_links G m hG x h1 h2 h3

end Theorems

#print axioms two_le_of_both
#print axioms le_count_of_free_row
#print axioms le_count_of_second
#print axioms pow_lt_transversalCount
#print axioms two_mul_pow_le_transversalCount
#print axioms at_most_four_rows
#print axioms equality_one_or_two_rows
#print axioms equality_three_rows
#print axioms equality_four_rows
#print axioms links_for_equality
#print axioms first_of_forest
#print axioms first_of_three_rows
#print axioms first_of_two_labels
#print axioms two_partner_rows
#print axioms one_partner_row
#print axioms first_of_one_partner_row
#print axioms small_parts
#print axioms count_avoiding
#print axioms forest_of_five_rows
#print axioms small_links
#print axioms exists_of_sqrt
#print axioms small_links_of_sqrt

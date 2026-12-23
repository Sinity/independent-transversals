module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ShortRows.Certificate
public import ShortRows.Descent
public import ShortRows.UnionConstants

/-!
# Conflicting labels with few neighbours together

`Joint row adj r`: rows of `r` labels, and at most `r` neighbours of any two conflicting labels
together. A center and its blockers then cover at most `r` labels per blocker. So few marks contain
a transversal of nearly all rows: `Joint.sum_rate_pow`. If moreover every label outside the rows
`H` has at most `(1 - c) r` neighbours, then the stages work as before for the other rows, and the
rows `H` keep a label from any of the sets of marks: `Joint.count`.
-/

@[expose] public section

namespace ShortRows

open Finset
open scoped Classical

variable {R V : Type*} [Fintype R] [Fintype V] {row : V → R} {adj : V → V → Prop}

/-- Rows of `r` labels with at most `r` neighbours of two conflicting labels together. -/
structure Joint (row : V → R) (adj : V → V → Prop) (r : ℕ) : Prop where
  symm : ∀ u v, adj u v → adj v u
  ne : ∀ u v, adj u v → row u ≠ row v
  size : ∀ s, #{v | row v = s} = r
  union : ∀ u v, adj u v → #{w | adj u w ∨ adj v w} ≤ r
  hr : 0 < r

variable {r : ℕ}

omit [Fintype R] in
theorem Joint.card_rows (h : Joint row adj r) (S : Finset R) : #{v | row v ∈ S} = r * #S := by
  have := card_eq_sum_card_fiberwise (s := ({v | row v ∈ S} : Finset V)) (t := S) (f := row)
    fun v hv ↦ (mem_filter.mp hv).2
  rw [this, sum_congr rfl (g := fun _ ↦ r), sum_const, smul_eq_mul, mul_comm]
  intro s hs
  rw [← h.size s]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun e ↦ ⟨e ▸ hs, e⟩⟩

theorem Joint.card_le (h : Joint row adj r) : (Fintype.card V : ℝ) ≤ r * Fintype.card R := by
  have := h.card_rows univ
  simp only [mem_univ, filter_true, card_univ] at this
  rw [this]; push_cast; rfl

omit [Fintype R] in
theorem Joint.r_pos (h : Joint row adj r) : (0 : ℝ) < r := by exact_mod_cast h.hr

/-- **The coverage.** In a stuck state, the labels of the reached rows that are not uncovered are
covered by the old labels in open rows and by `r` labels for each blocker. -/
theorem Joint.coverage (h : Joint row adj r) {P T₀ T : Finset V} {l : List V}
    (hs : Stuck row adj univ (P ∩ univ) T₀ T l) {D : ℝ}
    (hD : ∀ t ∈ T₀, row t ∈ openRows row univ (P ∩ univ) T → (#{w | adj t w} : ℝ) ≤ D) :
    (r * #(openRows row univ (P ∩ univ) T) : ℝ) ≤ #(uncovered row adj univ T₀
      (openRows row univ (P ∩ univ) T) (blockers adj T l) l.toFinset) +
      #(T₀.filter fun t ↦ row t ∈ openRows row univ (P ∩ univ) T) * D := by
  set O := openRows row univ (P ∩ univ) T with hO
  set B := blockers adj T l with hB
  set X := T₀.filter fun t ↦ row t ∈ O with hX
  have hcen : ∀ b ∈ B, ∃ a ∈ l, adj a b := fun b hb ↦ (mem_blockers.mp hb).2
  let g : V → V := fun b ↦ if hb : b ∈ B then (hcen b hb).choose else b
  have hg : ∀ b ∈ B, g b ∈ l ∧ adj (g b) b := fun b hb ↦ by
    simp only [g, dite_eq_left hb]; exact (hcen b hb).choose_spec
  have hgs : ∀ a ∈ l, ∃ b ∈ B, g b = a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨t, ht, hat⟩ := hs.blocked i hi
    have htB : t ∈ B := mem_blockers.mpr ⟨ht, _, ha, hat⟩
    obtain ⟨hgl, hgt⟩ := hg t htB
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hgl
    have hij : j = i := hs.centers.unique ht hj hi (by rw [e]; exact hgt) hat
    subst hij
    exact ⟨t, htB, e.symm⟩
  have hsub : ({v | row v ∈ reached row adj O T l} : Finset V) ⊆
      (uncovered row adj univ T₀ O B l.toFinset ∪ X.biUnion fun t ↦ univ.filter (adj t)) ∪
        B.biUnion fun b ↦ univ.filter fun w ↦ adj (g b) w ∨ adj b w := by
    intro v hv
    have hvS : row v ∈ O ∪ B.image row := (mem_filter.mp hv).2
    by_cases h1 : ∃ t ∈ X, adj t v
    · obtain ⟨t, ht, e⟩ := h1
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨t, ht, by simpa using e⟩))
    by_cases h2 : ∃ b ∈ B, adj (g b) v ∨ adj b v
    · obtain ⟨b, hb, e⟩ := h2
      exact mem_union_right _ (mem_biUnion.mpr ⟨b, hb, by simpa using e⟩)
    push Not at h1 h2
    refine mem_union_left _ (mem_union_left _ (mem_uncovered.mpr ⟨mem_univ _, hvS,
      fun t ht hO e ↦ h1 t (mem_filter.mpr ⟨ht, hO⟩) (h.symm _ _ e),
      fun b hb e ↦ (h2 b hb).2 (h.symm _ _ e), fun a ha e ↦ ?_⟩))
    obtain ⟨b, hb, rfl⟩ := hgs a (List.mem_toFinset.mp ha)
    exact (h2 b hb).1 (h.symm _ _ e)
  have hcard : #({v | row v ∈ reached row adj O T l} : Finset V) = r * (#O + #B) := by
    rw [h.card_rows]; exact congrArg _ hs.card_reached
  have h3 : #(B.biUnion fun b ↦ univ.filter fun w ↦ adj (g b) w ∨ adj b w) ≤ #B * r :=
    card_biUnion_le_card_mul _ _ _ fun b hb ↦ h.union _ _ (hg b hb).2
  have h4 : (#(X.biUnion fun t ↦ univ.filter (adj t)) : ℝ) ≤ #X * D := by
    calc _ ≤ ((∑ t ∈ X, #(univ.filter (adj t)) : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
      _ = ∑ t ∈ X, (#(univ.filter (adj t)) : ℝ) := by push_cast; rfl
      _ ≤ ∑ t ∈ X, D := sum_le_sum fun t ht ↦ hD t (mem_filter.mp ht).1 (mem_filter.mp ht).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h5 : (r * (#O + #B) : ℕ) ≤ #(uncovered row adj univ T₀ O B l.toFinset) +
      #(X.biUnion fun t ↦ univ.filter (adj t)) + #B * r := by
    rw [← hcard]
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add (card_union_le _ _) h3
  have h6 : (r * (#O + #B) : ℝ) ≤ #(uncovered row adj univ T₀ O B l.toFinset) +
      #(X.biUnion fun t ↦ univ.filter (adj t)) + #B * r := by exact_mod_cast h5
  linarith

/-- **The first transversal.** Marks without a large certificate contain a partial transversal that
misses fewer than `x` rows. -/
theorem Joint.first (h : Joint row adj r) {P : Finset V} {x : ℝ}
    (hP : ¬ Certified row adj univ ∅ ∅ (2 * Fintype.card R) (x * r) P) :
    ∃ Y, Partial row adj Y ∧ Y ⊆ P ∧ Fintype.card R - x < #Y := by
  obtain ⟨T, l, hs⟩ := exists_stuck h.symm h.ne (allowed_empty (adj := adj) univ (P ∩ univ))
  refine ⟨T, hs.allowed.part, fun t ht ↦
    (mem_inter.mp ((hs.allowed.labels t ht).resolve_right (notMem_empty _))).1, ?_⟩
  by_contra hcon
  push Not at hcon
  refine hP (hs.certified h.symm hs.two_mul_card_blockers ?_)
  have h1 : (Fintype.card R : ℝ) ≤ #(openRows row univ (P ∩ univ) T) + #T := by
    have : (univ : Finset R) ⊆ openRows row univ (P ∩ univ) T ∪ T.image row := fun s _ ↦ by
      by_cases hs' : ∃ t ∈ T, row t = s
      · exact mem_union_right _ (mem_image.mpr hs')
      · push Not at hs'
        exact mem_union_left _ (mem_openRows.mpr ⟨mem_univ _, fun t ht e ↦ absurd e (hs' t ht)⟩)
    exact_mod_cast (card_le_card this).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  have h2 := h.coverage hs (D := 0) fun t ht ↦ absurd ht (notMem_empty t)
  rw [mul_zero, add_zero] at h2
  refine le_trans ?_ h2
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) h.r_pos.le

variable {c : ℝ} {H : Finset R}

/-- One descending stage. The old labels in the rows `H` count as marked. -/
theorem Joint.stage (h : Joint row adj r) (hc : 0 < c) (hc1 : c ≤ 1)
    (degree : ∀ v, row v ∉ H → (#{w | adj v w} : ℝ) ≤ (1 - c) * r) {Y₀ : Finset V}
    (hY : Full row adj Y₀) {P : Finset V} {x : ℝ}
    (hP : ¬ Certified row adj univ Y₀ H (2 * Fintype.card R) (x * (c * r)) P) :
    ∃ Y, Full row adj Y ∧ (∀ v ∈ Y, v ∈ P ∨ v ∈ Y₀) ∧
      (#(Y.filter fun v ↦ row v ∉ H ∧ v ∉ P) : ℝ) ≤ x := by
  set P' := P ∪ Y₀.filter (row · ∈ H) with hP'
  have h₀ : Allowed row adj univ (P' ∩ univ) Y₀ Y₀ :=
    ⟨hY.1, fun _ _ ↦ mem_univ _, fun _ h ↦ .inr h, fun t ht ↦ ⟨t, ht, rfl⟩⟩
  obtain ⟨T, l, hs⟩ := exists_stuck h.symm h.ne h₀
  have hlab : ∀ t ∈ T, t ∈ P' ∨ t ∈ Y₀ := fun t ht ↦ by simpa using hs.allowed.labels t ht
  have hfull : ∀ s, ∃ t ∈ T, row t = s := fun s ↦ by
    obtain ⟨t, ht, rfl⟩ := hY.2 s
    exact hs.allowed.kept t ht
  refine ⟨T, ⟨hs.allowed.part, hfull⟩, fun v hv ↦ ?_, ?_⟩
  · rcases hlab v hv with h | h
    · exact (mem_union.mp h).imp_right fun h ↦ (mem_filter.mp h).1
    · exact .inr h
  set O := openRows row univ (P' ∩ univ) T with hOdef
  have hOH : O ⊆ Hᶜ := fun s hs' ↦ mem_compl.mpr fun hsH ↦ by
    obtain ⟨t, ht, rfl⟩ := hfull s
    refine (mem_openRows.mp hs').2 t ht rfl (mem_inter.mpr ⟨?_, mem_univ _⟩)
    exact (hlab t ht).elim id fun h ↦ mem_union_right _ (mem_filter.mpr ⟨h, hsH⟩)
  by_contra hcon
  push Not at hcon
  have hO : x < #O := by
    refine hcon.trans_le (Nat.cast_le.mpr ((card_le_card fun v hv ↦ ?_).trans hs.card_unmarked_le))
    obtain ⟨hvT, hvH, hvP⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hvT, fun hv' ↦ ?_⟩
    exact (mem_union.mp hv').elim hvP fun h ↦ hvH (mem_filter.mp h).2
  refine hP (hs.certified_known h.symm subset_union_left Subset.rfl hOH
    hs.two_mul_card_blockers ?_)
  have h1 := h.coverage hs fun t _ hO ↦ degree t (mem_compl.mp (hOH hO))
  have h2 : (#(Y₀.filter fun t ↦ row t ∈ O) : ℝ) ≤ #O := by
    exact_mod_cast card_le_card_of_injOn row (fun t ht ↦ (mem_filter.mp ht).2)
      fun s hs t ht e ↦ (hY.1 s (mem_filter.mp hs).1 t (mem_filter.mp ht).1).2 e
  have h3 : 0 ≤ (1 - c) * r := mul_nonneg (by linarith) h.r_pos.le
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  have h5 := mul_le_mul_of_nonneg_right hO.le (mul_pos hc h.r_pos).le
  linarith

variable [Nonempty R]

/-- The marks for the first transversal have no large certificate. -/
theorem Joint.start (h : Joint row adj r) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (49 / 50 : ℝ) ≤ ∑ P : Finset V, prob (rate r (startRate ε)) P *
      (if ¬ Certified row adj univ ∅ ∅ (2 * Fintype.card R) (ε * Fintype.card R * r) P
        then 1 else 0) := by
  refine le_trans (by norm_num) (sum_prob_not (f := 1 / 50) ((sum_prob_certified_le (adj := adj)
    (row := row) h.r_pos h.card_le univ (by simp)
    (by linarith [one_le_startRate h0 h1]) _).trans (le_trans (le_of_eq ?_)
    (start_fail h0 h1 (Fintype.card_pos (α := R))))))
  rw [card_empty, add_zero, ← mul_assoc (startRate ε), mul_div_cancel_right₀ _ h.r_pos.ne']

/-- Few marks contain a partial transversal that misses fewer than `ε n` rows. So there are many. -/
theorem Joint.sum_rate_pow (h : Joint row adj r) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (49 / 50 : ℝ) ≤ ∑ Y : Finset V with Partial row adj Y ∧
      Fintype.card R - ε * Fintype.card R < #Y, (startRate ε / r) ^ #Y := by
  have hk : 0 ≤ startRate ε := by linarith [one_le_startRate h0 h1]
  have p0 := rate_nonneg h.r_pos.le hk
  have hmem : ∀ Y : Finset V, ∑ P : Finset V, prob (rate r (startRate ε)) P *
      (if Y ⊆ P then 1 else 0) = rate r (startRate ε) ^ #Y := fun Y ↦ by
    have := sum_prob_subset_disjoint (rate r (startRate ε)) (disjoint_empty_right Y)
    simpa using this
  calc _ ≤ _ := h.start h0 h1
    _ ≤ ∑ P : Finset V, prob (rate r (startRate ε)) P * ∑ Y : Finset V with Partial row adj Y ∧
          Fintype.card R - ε * Fintype.card R < #Y, (if Y ⊆ P then 1 else 0) := by
        refine sum_le_sum fun P _ ↦ mul_le_mul_of_nonneg_left ?_
          (prob_nonneg p0 (rate_le_one _ _) P)
        split_ifs with hP
        · exact sum_nonneg fun Y _ ↦ indicator_nonneg _
        · obtain ⟨Y, hY, hsub, hcard⟩ := h.first hP
          refine le_trans ?_ (single_le_sum (fun Y _ ↦ indicator_nonneg (Y ⊆ P))
            (mem_filter.mpr ⟨mem_univ Y, hY, hcard⟩))
          rw [ite_eq_left hsub]
    _ = ∑ Y : Finset V with Partial row adj Y ∧ Fintype.card R - ε * Fintype.card R < #Y,
          rate r (startRate ε) ^ #Y := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun Y _ ↦ hmem Y
    _ ≤ _ := sum_le_sum fun Y _ ↦ pow_le_pow_left₀ p0 (rate_le _ _) _

omit [Fintype V] [Nonempty R] in
/-- A partial transversal that misses fewer than one row misses none. -/
theorem Partial.full {Y : Finset V} (h : Partial row adj Y) (hY : Fintype.card R ≤ #Y) :
    Full row adj Y := by
  refine ⟨h, fun s ↦ mem_image.mp ?_⟩
  rw [eq_univ_of_card (Y.image row) (le_antisymm (card_le_univ _) ?_)]
  · exact mem_univ s
  · rwa [card_image_of_injOn fun u hu v hv e ↦ (h u hu v hv).2 e]

/-- **The count without a bound for single labels.** -/
theorem Joint.count_start (h : Joint row adj r) :
    49 / 50 * (r / (12 * Fintype.card R * (1 + Real.log (Fintype.card R)))) ^ Fintype.card R ≤
      (#(univ.filter (Full row adj)) : ℝ) := by
  set n := Fintype.card R with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos (α := R)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos (α := R)
  have h1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn0).mpr hn1
  have key := h.sum_rate_pow (by positivity) h1
  have hk : 0 < startRate (1 / n) := by linarith [one_le_startRate (by positivity) h1]
  rw [← startRate_one_div]
  have : (49 / 50 : ℝ) ≤ #(univ.filter (Full row adj)) * (startRate (1 / n) / r) ^ n := by
    refine key.trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    have hfull : ∀ Y : Finset V, Partial row adj Y ∧
        (Fintype.card R : ℝ) - 1 / n * Fintype.card R < #Y → Full row adj Y := fun Y ⟨hY, hc⟩ ↦ by
      rw [← hn, one_div_mul_cancel hn0.ne'] at hc
      refine hY.full (Nat.lt_add_one_iff.mp ?_)
      exact_mod_cast (by linarith : (n : ℝ) < #Y + 1)
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Y hY ↦ ?_) fun _ _ _ ↦ ?_)
      (le_of_eq (sum_congr rfl fun Y hY ↦ ?_))
    · exact mem_filter.mpr ⟨mem_univ _, hfull Y (mem_filter.mp hY).2⟩
    · have := h.r_pos; positivity
    · rw [(mem_filter.mp hY).2.card]
  have hr := h.r_pos
  calc _ ≤ #(univ.filter (Full row adj)) * (startRate (1 / n) / r) ^ n *
        (r / startRate (1 / n)) ^ n := by gcongr
    _ = _ := by
        rw [mul_assoc, ← mul_pow, div_mul_div_cancel₀ hr.ne', div_self hk.ne', one_pow, mul_one]

/-- **Partial transversals that miss few rows.** -/
theorem Joint.count_partial (h : Joint row adj r) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hk : startRate ε ≤ r) :
    49 / 50 * (r / startRate ε) ^ ((1 - ε) * Fintype.card R) ≤
      (#{Y : Finset V | Partial row adj Y ∧ (1 - ε) * Fintype.card R ≤ #Y} : ℝ) := by
  have hr := h.r_pos
  have hk0 : 0 < startRate ε := by linarith [one_le_startRate h0 h1]
  have hx0 : 0 < startRate ε / r := by positivity
  have hx1 : startRate ε / r ≤ 1 := (div_le_one hr).mpr hk
  have : (49 / 50 : ℝ) ≤ #{Y : Finset V | Partial row adj Y ∧ (1 - ε) * Fintype.card R ≤ #Y} *
      (startRate ε / r) ^ ((1 - ε) * Fintype.card R) := by
    refine (h.sum_rate_pow h0 h1).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum_of_subset_of_nonneg (fun Y hY ↦ ?_) fun _ _ _ ↦ by positivity).trans
      (sum_le_sum fun Y hY ↦ ?_)
    · obtain ⟨-, h2, h3⟩ := mem_filter.mp hY
      exact mem_filter.mpr ⟨mem_univ _, h2, by linarith⟩
    · rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (mem_filter.mp hY).2.2
  calc _ ≤ #{Y : Finset V | Partial row adj Y ∧ (1 - ε) * Fintype.card R ≤ #Y} *
        (startRate ε / r) ^ ((1 - ε) * Fintype.card R) *
        (r / startRate ε) ^ ((1 - ε) * Fintype.card R) := by gcongr
    _ = _ := by
        rw [mul_assoc, ← Real.mul_rpow hx0.le (by positivity), div_mul_div_cancel₀ hr.ne',
          div_self hk0.ne', Real.one_rpow, mul_one]

/-- **The count.** With `L = log (1 / c)` there are at least
`(c r / (50 (7 + 2 L))) ^ (n - h) (c r / (3000 n (1 + log n + L))) ^ h` independent transversals,
if only labels in `h` rows have more than `(1 - c) r` neighbours. -/
theorem Joint.count (h : Joint row adj r) (hc : 0 < c) (hc1 : c ≤ 1)
    (degree : ∀ v, row v ∉ H → (#{w | adj v w} : ℝ) ≤ (1 - c) * r) :
    (c * r / (50 * (7 + 2 * Real.log (1 / c)))) ^ (Fintype.card R - #H) *
      (c * r / (3000 * Fintype.card R *
        (1 + Real.log (Fintype.card R) + Real.log (1 / c)))) ^ #H ≤
      (#(univ.filter (Full row adj)) : ℝ) := by
  set n := Fintype.card R with hn
  have hn0 : 0 < n := Fintype.card_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr := h.r_pos
  have hL : 0 ≤ Real.log (1 / c) := Real.log_nonneg (one_le_one_div hc hc1)
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  obtain ⟨J, hJ, hJ'⟩ := exists_stages hn0
  have k1 : ∀ j, 1 ≤ unionRate c n J j := one_le_unionRate hc hc1 hn0
  set p : ℕ → ℝ := fun j ↦ rate r (unionRate c n J j) with hp
  have p0 : ∀ j, 0 ≤ p j := fun j ↦ rate_nonneg hr.le (zero_le_one.trans (k1 j))
  have p1 : ∀ j, p j ≤ 1 := fun j ↦ rate_le_one _ _
  have hstep : ∀ j < J, ∀ Y₀, Full row adj Y₀ → 1 - (3 / 8 : ℝ) ^ (j + 2) ≤ ∑ P : Finset V,
      prob (p j) P * (if Improves row adj H ((0 : ℕ) : ℝ) j Y₀ P then 1 else 0) := by
    intro j hj Y₀ hY
    have hold : #(Y₀.filter (row · ∈ H)) ≤ #H :=
      card_le_card_of_injOn row (fun t ht ↦ (mem_filter.mp ht).2)
        fun s hs t ht e ↦ (hY.1 s (mem_filter.mp hs).1 t (mem_filter.mp ht).1).2 e
    have hfail := (sum_prob_certified_le (adj := adj) (row := row) hr h.card_le univ hold
      (k1 j) (2 * n) (w := (n : ℝ) / 2 ^ (j + 1) * (c * r))).trans
      (union_stage_fail hc hc1 hn0 h.hr (card_le_univ H) hj)
    refine (sum_prob_not hfail).trans (sum_le_sum fun P _ ↦ mul_le_mul_of_nonneg_left
      (indicator_mono fun hP ↦ ?_) (prob_nonneg (p0 j) (p1 j) P))
    obtain ⟨Y, hYf, hsub, hfew⟩ := h.stage hc hc1 degree hY hP
    exact ⟨Y, hYf, hsub, hfew.trans (by simp [hn])⟩
  have hstart := h.start (ε := 1 / n) (by positivity)
    ((div_le_one hn').mpr (by exact_mod_cast hn0))
  have hpJ : p J = rate r (startRate (1 / n)) :=
    congrArg (rate r) (ite_eq_right (lt_irrefl J))
  rw [← hpJ] at hstart
  have hsucc : (3 / 4 : ℝ) ≤ mean p fun ω : Fin (J + 1) → Finset V ↦
      if Descended row adj H ((0 : ℕ) : ℝ) ∅ J ω then 1 else 0 := by
    refine le_trans (by norm_num) (mul_le_mean_succ p0 p1 (s := 31 / 40) (by norm_num) hstart
      fun P hP ↦ ?_)
    obtain ⟨Y₀, hY₀, hsub, hcard⟩ := h.first hP
    rw [← hn, one_div_mul_cancel hn'.ne'] at hcard
    have hfull : Full row adj Y₀ := hY₀.full (Nat.lt_add_one_iff.mp
      (by exact_mod_cast (by linarith : (n : ℝ) < #Y₀ + 1)))
    have h1 := descend p0 p1 hstep J le_rfl Y₀ hfull
    have h2 := sum_stage_fail J
    exact le_trans (by linarith) (h1.trans (mean_mono p0 p1 fun ω ↦ indicator_mono fun hω ↦
      hω.snoc fun v hv ↦ .inl (hsub hv)))
  set q := (7 + 2 * Real.log (1 / c)) / (c * r) with hq
  set K := 60 * n * (1 + Real.log n + Real.log (1 / c)) / (c * r) with hK
  have hq1 : ∑ i : Fin (J + 1), (1 / 6 : ℝ) ^ (min (i : ℕ) J + 1) * p i ≤ q := by
    calc _ ≤ ∑ i : Fin (J + 1), (1 / 6 : ℝ) ^ (min (i : ℕ) J + 1) * (unionRate c n J i / r) :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (rate_le _ _) (by positivity)
      _ = (∑ i : Fin (J + 1), (1 / 6 : ℝ) ^ (min (i : ℕ) J + 1) * unionRate c n J i) / r := by
          rw [sum_div]; exact sum_congr rfl fun i _ ↦ by ring
      _ ≤ (7 + 2 * Real.log (1 / c)) / c / r := by
          gcongr; exact sum_weight_unionRate hc hc1 hn0 hJ
      _ = _ := div_div _ _ _
  have hK1 : ∑ i : Fin (J + 1), p i ≤ K := by
    calc _ ≤ ∑ i : Fin (J + 1), unionRate c n J i / r := sum_le_sum fun i _ ↦ rate_le _ _
      _ = (∑ i : Fin (J + 1), unionRate c n J i) / r := (sum_div _ _ _).symm
      _ ≤ 60 * n * (1 + Real.log n + Real.log (1 / c)) / c / r := by
          gcongr; exact sum_unionRate hc hc1 hn0 hJ hJ'
      _ = _ := div_div _ _ _
  have key := count_of_success p0 p1 hn.symm (a := 1 / 6) (by norm_num) (by norm_num)
    hsucc hq1 hK1
  have hq0 : 0 < q := by positivity
  have hK0 : 0 < K := by positivity
  have e1 : c * r / (50 * (7 + 2 * Real.log (1 / c))) = 1 / 50 / q := by
    rw [hq]; field_simp
  have e2 : c * r / (3000 * n * (1 + Real.log n + Real.log (1 / c))) = 1 / 50 / K := by
    rw [hK]; field_simp; norm_num
  have e3 : (1 / 50 : ℝ) ^ n ≤ (1 / 6) ^ (0 * J + 2 * n) * (3 / 4) := by
    calc (1 / 50 : ℝ) ^ n = (1 / 6) ^ (0 * J + 2 * n) * (18 / 25) ^ n := by
          rw [zero_mul, zero_add, pow_mul, ← mul_pow]; norm_num
      _ ≤ _ := by gcongr; exact (pow_le_of_le_one (by norm_num) (by norm_num) hn0.ne').trans
                    (by norm_num)
  rw [e1, e2, div_pow (1 / 50), div_pow (1 / 50), div_mul_div_comm,
    pow_sub_mul_pow _ (card_le_univ H), div_le_iff₀ (by positivity)]
  calc _ ≤ _ := e3
    _ ≤ _ := key
    _ = _ := by ring

end ShortRows

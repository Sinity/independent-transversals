module

public import Prescribed.Exchange

/-!
# Rows of different sizes with few conflicts

Let `size v` be the number of labels in the row of `v`. Suppose that at most `min (size x) (size
y)` labels are in conflict with `x` or with `y` whenever `x` and `y` are in conflict, and that
every label in a row that is not among the largest rows has at most one conflict. Then there is a
random partial transversal that contains every label `v` with probability `1 / size v`. As these
probabilities have sum `1` in every row, it has a label in every row.

As in the proof for rows of equal size, it is enough to find a partial transversal `Y ≠ ∅` with
marked labels for which `∑ v, p v * load v ≤ |Y|`. If the small rows have no transversal with
marked labels, the search in these rows gives such a set. Otherwise start the search with a
transversal of the small rows, and enlarge the set `Y₀` that it finds until every small row with a
label in conflict with `Y` contains a label of `Y`. Then `load` is at most `1` in the small rows
and `0` in small rows without a label of `Y`, and its sum over all labels is at most `∑ y ∈ Y,
size y`. Because the weights are larger in smaller rows, this is enough.
-/

@[expose] public section

namespace Prescribed
open Finset

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
  {G : SimpleGraph V} {row : V → ι} {w : V → ℝ} {Y : Finset V} {b : ℕ}

/-- The number of labels in the row of `v`. -/
def size (row : V → ι) (v : V) : ℕ := #{u | row u = row v}

omit [DecidableEq V] in
theorem size_pos (v : V) : 0 < size row v := card_pos.2 ⟨v, by simp⟩

omit [DecidableEq V] in
theorem size_congr {u v : V} (h : row u = row v) : size row u = size row v := by
  simp only [size, h]

omit [DecidableEq V] in
theorem sum_inv_size_le (i : ι) : ∑ v with row v = i, (size row v : ℝ)⁻¹ ≤ 1 := by
  obtain h | ⟨u, hu⟩ := ({v | row v = i} : Finset V).eq_empty_or_nonempty
  · rw [h, sum_empty]
    exact zero_le_one
  · obtain rfl : row u = i := by simpa using hu
    rw [sum_congr rfl fun v hv => by rw [size_congr (mem_filter.1 hv).2], sum_const, nsmul_eq_mul]
    exact (mul_inv_cancel₀ (Nat.cast_ne_zero.2 (size_pos u).ne')).le

open scoped Classical in
/-- Enlarge `Y₀` inside a partial transversal `X` until every small row that has a label with
`w > 0` in conflict with `Y` contains a label of `Y`. -/
theorem exists_closure {X Y₀ : Finset V} (hY₀ : Y₀ ⊆ X)
    (hX : ∀ v, 0 < w v → size row v < b → row v ∈ X.image row) :
    ∃ Y, Y₀ ⊆ Y ∧ Y ⊆ X ∧
      (∀ y ∈ Y, y ∉ Y₀ → size row y < b ∧ ∃ u, row u = row y ∧ ∃ y' ∈ Y, G.Adj u y') ∧
      ∀ v, 0 < w v → size row v < b → ∀ y ∈ Y, G.Adj v y → row v ∈ Y.image row := by
  obtain ⟨Y, hY, max⟩ := exists_max_image ({Y ∈ X.powerset | Y₀ ⊆ Y ∧ ∀ y ∈ Y, y ∉ Y₀ →
    size row y < b ∧ ∃ u, row u = row y ∧ ∃ y' ∈ Y, G.Adj u y'}) card
    ⟨Y₀, mem_filter.2 ⟨mem_powerset.2 hY₀, Subset.rfl, fun y hy h => absurd hy h⟩⟩
  obtain ⟨hYX, hYY, reason⟩ := mem_filter.1 hY
  have hYX := mem_powerset.1 hYX
  refine ⟨Y, hYY, hYX, reason, fun v hv small y hy hvy => ?_⟩
  by_contra hrow
  obtain ⟨x, hx, hxv⟩ := mem_image.1 (hX v hv small)
  have hxY : x ∉ Y := fun h => hrow (hxv ▸ mem_image_of_mem row h)
  have := max (insert x Y) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hx hYX),
    hYY.trans (subset_insert x Y), fun z hz hz₀ => ?_⟩)
  · rw [card_insert_of_notMem hxY] at this
    omega
  · obtain rfl | hz := mem_insert.1 hz
    · exact ⟨size_congr hxv ▸ small, v, hxv.symm, y, mem_insert_of_mem hy, hvy⟩
    · obtain ⟨h, u, hu, y', hy', huy⟩ := reason z hz hz₀
      exact ⟨h, u, hu, y', mem_insert_of_mem hy', huy⟩

open scoped Classical in
/-- The sum of `load` over all labels is at most the number of labels in the rows of `Y`. -/
theorem sum_load_le {Y₀ : Finset V} {a : V → V} (hY₀ : Y₀ ⊆ Y)
    (union : ∀ y ∈ Y₀, #{v | G.Adj y v ∨ G.Adj (a y) v} ≤ size row y)
    (dom : ∀ v ∈ marked row w, row v ∈ Y₀.image row → ∃ y ∈ Y₀, G.Adj v y ∨ G.Adj v (a y))
    (added : ∀ y ∈ Y, y ∉ Y₀ → #{v | G.Adj y v} ≤ 1 ∧ ∃ u, row u = row y ∧ ∃ y' ∈ Y, G.Adj u y') :
    ∑ v, load G row w Y v ≤ ∑ y ∈ Y, size row y := by
  -- the loose labels in the rows of `Y₀` and in the other rows of `Y`
  set U₀ : Finset V := {v ∈ loose G row w Y | row v ∈ Y₀.image row} with hU₀
  have h0 : ∑ v, #{y ∈ Y₀ | G.Adj v y} + #U₀ ≤ ∑ y ∈ Y₀, size row y := by
    have := sum_conflicts_le (G := G) (Y := Y₀) (U := U₀) (a := a) (p := fun _ => 1)
      (s := fun y => size row y) (fun _ => zero_le_one)
      (fun y hy => by simpa using union y hy)
      (fun v hv y hy => (mem_loose.1 (mem_filter.1 hv).1).2.2 y (hY₀ hy)) fun v hv => by
        obtain ⟨hv, hrow⟩ := mem_filter.1 hv
        obtain ⟨hvW, -, free⟩ := mem_loose.1 hv
        obtain ⟨y, hy, h⟩ := dom v hvW hrow
        exact ⟨y, hy, h.resolve_left (free y (hY₀ hy))⟩
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  have h1 : ∑ v, #{y ∈ Y \ Y₀ | G.Adj v y} + #(loose G row w Y \ U₀) ≤
      ∑ y ∈ Y \ Y₀, size row y := by
    have e : ∑ v, #{y ∈ Y \ Y₀ | G.Adj v y} = ∑ y ∈ Y \ Y₀, #{v | G.Adj y v} := by
      simp only [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun v _ => by simp [G.adj_comm]
    have sub : loose G row w Y \ U₀ ⊆
        (Y \ Y₀).biUnion fun y => {v ∈ loose G row w Y | row v = row y} := by
      intro v hv
      obtain ⟨hv, hv₀⟩ := mem_sdiff.1 hv
      obtain ⟨y, hy, hyv⟩ := mem_image.1 (mem_loose.1 hv).2.1
      refine mem_biUnion.2 ⟨y, mem_sdiff.2 ⟨hy, fun h => hv₀ ?_⟩, mem_filter.2 ⟨hv, hyv.symm⟩⟩
      exact mem_filter.2 ⟨hv, hyv ▸ mem_image_of_mem row h⟩
    rw [e]
    refine (Nat.add_le_add_left ((card_le_card sub).trans card_biUnion_le) _).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun y hy => ?_
    obtain ⟨hy, hy₀⟩ := mem_sdiff.1 hy
    obtain ⟨one, u, hu, y', hy', huy⟩ := added y hy hy₀
    have : #{v ∈ loose G row w Y | row v = row y} < size row y := by
      refine card_lt_card (ssubset_iff_of_subset (fun v hv => ?_) |>.2
        ⟨u, by simp [hu], fun h => ?_⟩)
      · simpa using (mem_filter.1 hv).2
      · exact (mem_loose.1 (mem_filter.1 h).1).2.2 y' hy' huy
    omega
  have h2 : ∑ v, load G row w Y v = ∑ v, #{y ∈ Y₀ | G.Adj v y} +
      ∑ v, #{y ∈ Y \ Y₀ | G.Adj v y} + #(loose G row w Y) := by
    simp only [load, sum_add_distrib]
    congr 1
    · rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union,
        union_sdiff_of_subset hY₀]
    · rw [← card_filter, filter_mem_eq_inter, univ_inter]
  have h3 : #(loose G row w Y \ U₀) + #U₀ = #(loose G row w Y) :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have h4 := sum_sdiff (f := fun y => size row y) hY₀
  omega

open scoped Classical in
/-- **Rows of different sizes.** Let at most `min (size x) (size y)` labels be in conflict with `x`
or with `y` whenever `x` and `y` are in conflict. Let `b` be at least the size of every row, and let
every label in a row of fewer than `b` labels have at most one conflict. Then there is a random
partial transversal that contains every label `v` with probability `1 / size v`. -/
theorem exists_law_of_small_rows
    (union : ∀ x y, G.Adj x y → #{v | G.Adj x v ∨ G.Adj y v} ≤ min (size row x) (size row y))
    (hb : ∀ v, size row v ≤ b) (small : ∀ v, size row v < b → #{u | G.Adj v u} ≤ 1) :
    ∃ μ, IsLaw (partials G row) μ ∧ ∀ v, marginal μ v = (size row v : ℝ)⁻¹ := by
  by_contra none
  have p0 : ∀ v, 0 ≤ (size row v : ℝ)⁻¹ := fun v => by positivity
  obtain ⟨w, hw, noTransversal, light⟩ := exists_potential p0 sum_inv_size_le none
  -- the small rows with `w > 0`
  let Q₀ : Finset ι := ({v | 0 < w v ∧ size row v < b} : Finset V).image row
  have hQ₀ : ∀ {v}, row v ∈ Q₀ → size row v < b := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := mem_image.1 hv
    exact size_congr huv ▸ (mem_filter.1 hu).2.2
  have sub : Q₀ ⊆ positiveRows row w := by
    intro i hi
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hi
    exact mem_positiveRows.2 ⟨u, (mem_filter.1 hu).2.1, rfl⟩
  by_cases some : ∃ X ⊆ marked row w, IsPartial G row X ∧ X.image row = Q₀
  · -- start with a transversal of the small rows
    obtain ⟨X, Y₀, a, hX, partialX, hQX, -, hY₀X, ne, center, dom⟩ :=
      exists_dominating (fun i hi => exists_marked hi) noTransversal sub some
    obtain ⟨Y, hY₀, hYX, added, closed⟩ := exists_closure (G := G) (w := w) (b := b) hY₀X
      fun v hv h => hQX (mem_image_of_mem row (mem_filter.2 ⟨mem_univ v, hv, h⟩))
    refine (light Y (hYX.trans hX) (partialX.subset hYX) (ne.mono hY₀)).not_ge ?_
    have total : ∑ v, load G row w Y v ≤ ∑ y ∈ Y, size row y :=
      sum_load_le hY₀ (fun y hy => (union y (a y) (center y hy).2.2).trans (min_le_left _ _)) dom
        fun y hy h => ⟨small y (added y hy h).1, (added y hy h).2⟩
    -- the load in the small rows
    have inSmall : ∀ v, 0 < w v → size row v < b →
        load G row w Y v ≤ if row v ∈ Y.image row then 1 else 0 := by
      intro v hv h
      by_cases hrow : row v ∈ Y.image row
      · rw [ite_eq_left hrow, load]
        by_cases free : ∀ y ∈ Y, ¬G.Adj v y
        · rw [filter_eq_empty_iff.2 fun {y} hy => free y hy, card_empty, zero_add]
          split_ifs <;> simp
        · rw [ite_eq_right fun h' => free (mem_loose.1 h').2.2, add_zero]
          exact (card_le_card fun y hy => by simpa using (mem_filter.1 hy).2).trans (small v h)
      · rw [ite_eq_right hrow, load, ite_eq_right fun h' => hrow (mem_loose.1 h').2.1,
          filter_eq_empty_iff.2 fun {y} hy hvy => hrow (closed v hv h y hy hvy)]
        simp
    -- weights are `1 / b`, and more in the small rows
    have b_pos : (0 : ℝ) < b := by
      obtain ⟨y, -⟩ := ne
      exact_mod_cast (size_pos y).trans_le (hb y)
    have extra : ∀ v, 0 ≤ (size row v : ℝ)⁻¹ - (b : ℝ)⁻¹ := fun v => sub_nonneg.2 <|
      inv_anti₀ (Nat.cast_pos.2 (size_pos v)) (Nat.cast_le.2 (hb v))
    have rowSum : ∑ v with row v ∈ Y.image row, ((size row v : ℝ)⁻¹ - (b : ℝ)⁻¹) =
        ∑ y ∈ Y, (1 - size row y * (b : ℝ)⁻¹) := by
      have : ({v | row v ∈ Y.image row} : Finset V) = Y.biUnion fun y => {v | row v = row y} := by
        ext v
        simp [eq_comm]
      rw [this, sum_biUnion]
      · refine sum_congr rfl fun y _ => ?_
        rw [sum_congr rfl fun v hv => by rw [size_congr (mem_filter.1 hv).2], sum_const,
          nsmul_eq_mul, mul_sub]
        congr 1
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (size_pos y).ne')
      · intro y hy y' hy' hne
        refine disjoint_filter.2 fun v _ h h' => hne ?_
        exact partialX.inj y (hYX hy) y' (hYX hy') (h.symm.trans h')
    calc ∑ v with 0 < w v, (size row v : ℝ)⁻¹ * load G row w Y v
        = ∑ v with 0 < w v, (b : ℝ)⁻¹ * load G row w Y v +
            ∑ v with 0 < w v, ((size row v : ℝ)⁻¹ - (b : ℝ)⁻¹) * load G row w Y v := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun v _ => by ring
      _ ≤ (b : ℝ)⁻¹ * ∑ y ∈ Y, (size row y : ℝ) + ∑ y ∈ Y, (1 - size row y * (b : ℝ)⁻¹) := by
          refine add_le_add ?_ ?_
          · rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ univ)
              fun v _ _ => Nat.cast_nonneg _).trans ?_
            exact_mod_cast total
          · rw [← rowSum]
            simp only [sum_filter]
            refine sum_le_sum fun v _ => ?_
            by_cases hv : 0 < w v
            · rw [ite_eq_left hv]
              obtain h | h := (hb v).lt_or_eq
              · have : (load G row w Y v : ℝ) ≤ if row v ∈ Y.image row then 1 else 0 := by
                  exact_mod_cast inSmall v hv h
                refine (mul_le_mul_of_nonneg_left this (extra v)).trans (le_of_eq ?_)
                rw [mul_ite, mul_one, mul_zero]
              · rw [h, sub_self, zero_mul]
                split_ifs <;> exact le_rfl
            · rw [ite_eq_right hv]
              split_ifs
              exacts [extra v, le_rfl]
      _ = #Y := by
          rw [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, mul_one]
          ring
  · -- search in the small rows only
    obtain ⟨X, Y, a, hX, partialX, -, hXQ, hYX, ne, center, dom⟩ :=
      exists_dominating (Q₀ := ∅) (fun i hi => exists_marked (sub hi))
        (fun X hX hX' e => some ⟨X, hX, hX', e⟩) (empty_subset _)
        ⟨∅, empty_subset _, ⟨by simp, by simp⟩, by simp⟩
    refine (light Y (hYX.trans hX) (partialX.subset hYX) ne).not_ge ?_
    have cap : ∀ y ∈ Y, ∑ v with G.Adj y v ∨ G.Adj (a y) v, (size row v : ℝ)⁻¹ ≤ 1 := by
      intro y hy
      obtain ⟨-, hay, hya⟩ := center y hy
      have hy' : size row y < b := hQ₀ (hXQ (mem_image_of_mem row (hYX hy)))
      have e : ({v | G.Adj y v ∨ G.Adj (a y) v} : Finset V) = {a y, y} := by
        have h1 : ({v | G.Adj y v} : Finset V) = {a y} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.2 (by simpa using hya))
            (by simpa using small y hy')).symm
        have h2 : ({v | G.Adj (a y) v} : Finset V) = {y} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.2 (by simpa using hya.symm))
            (by simpa using small _ (hQ₀ hay))).symm
        rw [filter_or, h1, h2]
        rfl
      have two := union y (a y) hya
      rw [e, card_pair hya.ne'] at two
      have half : ∀ {v}, 2 ≤ size row v → (size row v : ℝ)⁻¹ ≤ 1 / 2 := fun h => by
        rw [one_div]
        exact inv_anti₀ two_pos (by exact_mod_cast h)
      rw [e, sum_pair hya.ne']
      linarith [half (two.trans (min_le_left _ _)), half (two.trans (min_le_right _ _))]
    have count := sum_conflicts_le (U := loose G row w Y) (s := fun _ => 1) p0 cap
      (fun v hv => (mem_loose.1 hv).2.2) fun v hv => by
        obtain ⟨hvW, hrow, free⟩ := mem_loose.1 hv
        obtain ⟨y, hy, h⟩ := dom v hvW hrow
        exact ⟨y, hy, h.resolve_left (free y hy)⟩
    rw [sum_const, nsmul_eq_mul, mul_one] at count
    exact (sum_load_mul_le p0).trans count

end Prescribed

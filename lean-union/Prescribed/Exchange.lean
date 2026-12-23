module

public import Prescribed.Nearest
public import Prescribed.Search

/-!
# What fails if no random partial transversal has the prescribed probabilities

Let `p ≥ 0` be weights on the labels, and suppose that no random partial transversal contains
every label `v` with probability `p v`. Take the one whose probabilities `q` are nearest to `p`,
and let `w = p - q`. Then `w ≥ 0`, and only partial transversals of largest weight `w` occur. Call
a label marked if `w` is positive there and largest in its row.

* The rows that contain a label with `w > 0` have no transversal with marked labels. Otherwise
  every set that occurs meets all these rows, and `p` would have sum more than `1` in them.
* For a partial transversal `Y` with marked labels, `load v` counts the labels of `Y` in conflict
  with `v`, and it counts `1` for a marked label in the rows of `Y` that has no such conflict. By
  exchanging labels one sees that `load` has sum at least `|Y|` on every partial transversal of
  largest weight. So `∑ v, p v * load v > |Y|` if `Y ≠ ∅`.

To reach a contradiction it is therefore enough to find a set `Y` for which this sum is at most
`|Y|`.
-/

@[expose] public section

namespace Prescribed
open Finset

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
  {G : SimpleGraph V} {row : V → ι} {p w : V → ℝ} {Y : Finset V}

open scoped Classical in
/-- The set of all partial transversals. -/
noncomputable def partials (G : SimpleGraph V) (row : V → ι) : Finset (Finset V) :=
  {M | IsPartial G row M}

omit [DecidableEq V] [DecidableEq ι] in
theorem mem_partials {M : Finset V} : M ∈ partials G row ↔ IsPartial G row M := by
  simp [partials]

open scoped Classical in
/-- The labels at which `w` is positive and largest in the row. -/
noncomputable def marked (row : V → ι) (w : V → ℝ) : Finset V :=
  {v | 0 < w v ∧ ∀ u, row u = row v → w u ≤ w v}

omit [DecidableEq V] in
theorem mem_marked {v : V} : v ∈ marked row w ↔ 0 < w v ∧ ∀ u, row u = row v → w u ≤ w v := by
  simp [marked]

open scoped Classical in
/-- The rows that contain a label with `w > 0`. -/
noncomputable def positiveRows (row : V → ι) (w : V → ℝ) : Finset ι :=
  ({v | 0 < w v} : Finset V).image row

omit [DecidableEq V] in
theorem mem_positiveRows {i : ι} : i ∈ positiveRows row w ↔ ∃ v, 0 < w v ∧ row v = i := by
  simp [positiveRows]

omit [DecidableEq V] in
theorem exists_marked {i : ι} (hi : i ∈ positiveRows row w) : ∃ v ∈ marked row w, row v = i := by
  obtain ⟨u, hu, rfl⟩ := mem_positiveRows.1 hi
  obtain ⟨v, hv, max⟩ := exists_max_image ({v | row v = row u} : Finset V) w ⟨u, by simp⟩
  have hv : row v = row u := by simpa using hv
  exact ⟨v, mem_marked.2 ⟨hu.trans_le (max u (by simp)), fun x hx => max x (by simp [hx, hv])⟩, hv⟩

open scoped Classical in
/-- The marked labels in the rows of `Y` that are in conflict with no label of `Y`. -/
noncomputable def loose (G : SimpleGraph V) (row : V → ι) (w : V → ℝ) (Y : Finset V) : Finset V :=
  {v | v ∈ marked row w ∧ row v ∈ Y.image row ∧ ∀ y ∈ Y, ¬G.Adj v y}

theorem mem_loose {v : V} : v ∈ loose G row w Y ↔
    v ∈ marked row w ∧ row v ∈ Y.image row ∧ ∀ y ∈ Y, ¬G.Adj v y := by
  simp [loose]

open scoped Classical in
/-- The number of labels of `Y` in conflict with `v`, or `1` if `v` is a marked label in a row of
`Y` without such a conflict. -/
noncomputable def load (G : SimpleGraph V) (row : V → ι) (w : V → ℝ) (Y : Finset V) (v : V) : ℕ :=
  #{y ∈ Y | G.Adj v y} + if v ∈ loose G row w Y then 1 else 0

theorem one_le_load {v : V} (hv : v ∈ marked row w) (hrow : row v ∈ Y.image row) :
    1 ≤ load G row w Y v := by
  classical
  by_cases h : ∀ y ∈ Y, ¬G.Adj v y
  · rw [load, ite_eq_left (mem_loose.2 ⟨hv, hrow, h⟩)]
    exact Nat.le_add_left _ _
  · push Not at h
    obtain ⟨y, hy, hvy⟩ := h
    exact le_add_right (card_pos.2 ⟨y, mem_filter.2 ⟨hy, hvy⟩⟩)

theorem load_of_mem (hY : Y ⊆ marked row w) (partialY : IsPartial G row Y) {y : V} (hy : y ∈ Y) :
    load G row w Y y = 1 := by
  classical
  have h : ∀ y' ∈ Y, ¬G.Adj y y' := partialY.indep y hy
  rw [load, ite_eq_left (mem_loose.2 ⟨hY hy, mem_image_of_mem row hy, h⟩),
    filter_eq_empty_iff.2 fun {y'} hy' => h y' hy', card_empty]

/-- **Exchange.** On a partial transversal of largest weight, `load` has sum at least `|Y|`. -/
theorem card_le_sum_load (hY : Y ⊆ marked row w) (partialY : IsPartial G row Y) {M : Finset V}
    (hM : IsPartial G row M) (heavy : ∀ T, IsPartial G row T → ∑ v ∈ T, w v ≤ ∑ v ∈ M, w v) :
    #Y ≤ ∑ v ∈ M, load G row w Y v := by
  classical
  induction h : #(Y \ M) using Nat.strong_induction_on generalizing M with
  | _ k ih =>
  by_cases touched : ∀ y ∈ Y \ M, ∃ v ∈ M, G.Adj v y
  · have h1 : #(Y \ M) ≤ ∑ v ∈ M, #{y ∈ Y | G.Adj v y} := by
      calc #(Y \ M) ≤ ∑ y ∈ Y \ M, #{v ∈ M | G.Adj v y} := by
            rw [card_eq_sum_ones]
            refine sum_le_sum fun y hy => ?_
            obtain ⟨v, hv, hvy⟩ := touched y hy
            exact card_pos.2 ⟨v, mem_filter.2 ⟨hv, hvy⟩⟩
        _ ≤ ∑ y ∈ Y, #{v ∈ M | G.Adj v y} := sum_le_sum_of_subset sdiff_subset
        _ = _ := by
            simp only [card_filter]
            exact sum_comm
    have h2 : #(Y ∩ M) ≤ ∑ v ∈ M, if v ∈ loose G row w Y then 1 else 0 := by
      rw [← card_filter]
      refine card_le_card fun y hy => ?_
      obtain ⟨hy, hyM⟩ := mem_inter.1 hy
      exact mem_filter.2 ⟨hyM, mem_loose.2 ⟨hY hy, mem_image_of_mem row hy, partialY.indep y hy⟩⟩
    have h3 := card_sdiff_add_card_inter Y M
    simp only [load, sum_add_distrib]
    omega
  · push Not at touched
    obtain ⟨y, hy, free⟩ := touched
    obtain ⟨hyY, hyM⟩ := mem_sdiff.1 hy
    obtain ⟨y0, ymax⟩ := mem_marked.1 (hY hyY)
    have hput := hM.put (v := y) fun x hx hyx => free x hx hyx.symm
    -- `M` has a label `v` in the row of `y`
    obtain ⟨v, hv, hvy⟩ : ∃ v ∈ M, row v = row y := by
      by_contra! h
      have e : put row M y = insert y M := by
        rw [put, filter_true_of_mem h]
      have := heavy _ hput
      rw [e, sum_insert hyM] at this
      linarith
    have e : put row M y = insert y (M.erase v) := by
      ext x
      simp only [mem_put, mem_insert, mem_erase]
      refine or_congr_right ⟨fun h => ⟨fun hx => h.2 (hx ▸ hvy), h.1⟩, fun h => ⟨h.2, fun hx => ?_⟩⟩
      exact h.1 (hM.inj x h.2 v hv (hx.trans hvy.symm))
    have hyM' : y ∉ M.erase v := fun h => hyM (mem_of_mem_erase h)
    have weight : ∑ x ∈ put row M y, w x = ∑ x ∈ M, w x - w v + w y := by
      rw [e, sum_insert hyM', ← add_sum_erase M w hv]
      ring
    have hle : w y ≤ w v := by
      have := heavy _ hput
      rw [weight] at this
      linarith
    have hvW : v ∈ marked row w :=
      mem_marked.2 ⟨y0.trans_le hle, fun u hu => (ymax u (hu.trans hvy)).trans hle⟩
    have hvY : v ∉ Y := fun h => hyM (partialY.inj v h y hyY hvy ▸ hv)
    have smaller : #(Y \ put row M y) < k := by
      rw [← h]
      refine card_lt_card (ssubset_iff_of_subset (fun x hx => ?_) |>.2 ⟨y, hy, ?_⟩)
      · obtain ⟨hxY, hx⟩ := mem_sdiff.1 hx
        refine mem_sdiff.2 ⟨hxY, fun hxM => hx ?_⟩
        rw [e]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun h => hvY (h ▸ hxY), hxM⟩)
      · exact fun h => (mem_sdiff.1 h).2 (mem_put.2 (.inl rfl))
    refine (ih _ smaller hput (fun T hT => (heavy T hT).trans ?_) rfl).trans ?_
    · rw [weight]
      linarith [ymax v hvy]
    · rw [e, sum_insert hyM', load_of_mem hY partialY hyY, ← add_sum_erase M _ hv]
      exact Nat.add_le_add_right (one_le_load hvW (hvy ▸ mem_image_of_mem row hyY)) _

omit [DecidableEq V] in
/-- If the rows with `w > 0` have a transversal with marked labels, then every partial transversal
of largest weight meets all these rows. -/
theorem positiveRows_subset {X M : Finset V} (hX : X ⊆ marked row w)
    (rowsX : X.image row = positiveRows row w) (hM : IsPartial G row M)
    (heavy : ∑ v ∈ X, w v ≤ ∑ v ∈ M, w v) : positiveRows row w ⊆ M.image row := by
  classical
  intro i hi
  by_contra hiM
  have hM0 : ∑ v ∈ M, w v ≤ ∑ v ∈ M with 0 < w v, w v := by
    rw [← sum_filter_add_sum_filter_not M (fun v => 0 < w v)]
    have := sum_nonpos fun v (hv : v ∈ M.filter fun v => ¬0 < w v) =>
      not_lt.1 (mem_filter.1 hv).2
    linarith
  have fibre : ∀ T : Finset V, (∀ v ∈ T, 0 < w v) →
      ∑ v ∈ T, w v = ∑ j ∈ positiveRows row w, ∑ v ∈ T with row v = j, w v := fun T hT =>
    (sum_fiberwise_of_maps_to (fun v hv => mem_positiveRows.2 ⟨v, hT v hv, rfl⟩) _).symm
  rw [fibre X fun v hv => (mem_marked.1 (hX hv)).1] at heavy
  have h := heavy.trans hM0
  rw [fibre _ fun v hv => (mem_filter.1 hv).2] at h
  have upper : ∀ j ∈ positiveRows row w, ∃ x, 0 < w x ∧ (∀ u, row u = j → w u ≤ w x) ∧
      w x ≤ ∑ v ∈ X with row v = j, w v := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (rowsX.symm ▸ hj)
    obtain ⟨x0, xmax⟩ := mem_marked.1 (hX hx)
    exact ⟨x, x0, xmax, single_le_sum (f := w)
      (fun v hv => (mem_marked.1 (hX (mem_filter.1 hv).1)).1.le) (mem_filter.2 ⟨hx, rfl⟩)⟩
  refine h.not_gt (sum_lt_sum (fun j hj => ?_) ⟨i, hi, ?_⟩)
  · obtain ⟨x, x0, xmax, lower⟩ := upper j hj
    refine le_trans ?_ lower
    obtain h0 | ⟨v, hv⟩ := ((M.filter fun v => 0 < w v).filter
      fun v => row v = j).eq_empty_or_nonempty
    · rw [h0, sum_empty]
      exact x0.le
    · have single : (M.filter fun v => 0 < w v).filter (fun v => row v = j) = {v} := by
        refine eq_singleton_iff_unique_mem.2 ⟨hv, fun u hu => ?_⟩
        simp only [mem_filter] at hu hv
        exact hM.inj u hu.1.1 v hv.1.1 (hu.2.trans hv.2.symm)
      rw [single, sum_singleton]
      exact xmax v (mem_filter.1 hv).2
  · obtain ⟨x, x0, -, lower⟩ := upper i hi
    refine lt_of_lt_of_le ?_ lower
    rw [filter_eq_empty_iff.2, sum_empty]
    · exact x0
    · intro v hv e
      exact hiM (mem_image.2 ⟨v, (mem_filter.1 hv).1, e⟩)

/-- If no random partial transversal has the probabilities `p`, then there is a function `w` with
`0 ≤ w ≤ p`, not zero, such that the rows with `w > 0` have no transversal with marked labels, and
`∑ v, p v * load v > |Y|` for every partial transversal `Y ≠ ∅` with marked labels. The sum may be
restricted to the labels with `w > 0`. -/
theorem exists_potential (hp : ∀ v, 0 ≤ p v) (rows : ∀ i, ∑ v with row v = i, p v ≤ 1)
    (none : ¬∃ μ, IsLaw (partials G row) μ ∧ ∀ v, marginal μ v = p v) :
    ∃ w : V → ℝ, (∀ v, w v ≤ p v) ∧
      (∀ X ⊆ marked row w, IsPartial G row X → X.image row ≠ positiveRows row w) ∧
      ∀ Y ⊆ marked row w, IsPartial G row Y → Y.Nonempty →
        (#Y : ℝ) < ∑ v with 0 < w v, p v * load G row w Y v := by
  classical
  have empty : IsPartial G row ∅ := ⟨by simp, by simp⟩
  obtain ⟨μ, law, hle, heavy⟩ := exists_nearest ⟨∅, mem_partials.2 empty⟩
    (fun S hS v => mem_partials.2 ((mem_partials.1 hS).subset (erase_subset v S))) hp
  set w : V → ℝ := fun v => p v - marginal μ v with hw
  have w0 : ∀ v, 0 ≤ w v := fun v => sub_nonneg.2 (hle v)
  have q0 : ∀ v, 0 ≤ marginal μ v := fun v => sum_nonneg fun S _ => law.nonneg S
  have occurs : ∀ S, μ S ≠ 0 → IsPartial G row S := fun S hS =>
    mem_partials.1 (by_contra fun h => hS (law.supp S h))
  -- a function that is large on all sets that occur has a large sum
  have mean : ∀ (c : V → ℝ) (k : ℝ), (∀ S, μ S ≠ 0 → k ≤ ∑ v ∈ S, c v) →
      k + ∑ v, w v * c v ≤ ∑ v, p v * c v := by
    intro c k hc
    have h1 : k ≤ ∑ v, marginal μ v * c v := by
      rw [sum_mul_marginal, ← one_mul k, ← law.total, sum_mul]
      refine sum_le_sum fun S _ => ?_
      by_cases h : μ S = 0
      · rw [h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hc S h) (law.nonneg S)
    have h2 : ∑ v, p v * c v = ∑ v, marginal μ v * c v + ∑ v, w v * c v := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => by simp only [hw]; ring
    linarith
  obtain ⟨u, hu⟩ : ∃ u, 0 < w u := by
    by_contra! h
    exact none ⟨μ, law, fun v => by linarith [le_antisymm (h v) (w0 v), show w v = _ from rfl]⟩
  refine ⟨w, fun v => sub_le_self _ (q0 v), fun X hX partialX rowsX => ?_,
    fun Y hY partialY ne => ?_⟩
  · -- every set that occurs meets the row of `u`
    have hrow : row u ∈ positiveRows row w := mem_positiveRows.2 ⟨u, hu, rfl⟩
    have h := mean (fun v => if row v = row u then 1 else 0) 1 fun S hS => by
      have := positiveRows_subset hX rowsX (occurs S hS)
        (heavy S hS X (mem_partials.2 partialX)) hrow
      obtain ⟨v, hv, hvu⟩ := mem_image.1 this
      refine le_trans ?_ (single_le_sum (f := fun v => if row v = row u then (1 : ℝ) else 0)
        (fun v _ => by split_ifs <;> norm_num) hv)
      simp [hvu]
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at h
    have := single_le_sum (f := w) (s := {v | row v = row u}) (fun v _ => w0 v) (a := u) (by simp)
    linarith [rows (row u)]
  · have h := mean (fun v => if 0 < w v then (load G row w Y v : ℝ) else 0) #Y fun S hS => by
      have e : ∑ v ∈ S with 0 < w v, w v = ∑ v ∈ S, w v :=
        sum_filter_of_ne fun v _ h => (w0 v).lt_of_ne' h
      rw [← sum_filter]
      exact_mod_cast card_le_sum_load hY partialY ((occurs S hS).subset (filter_subset _ S))
        fun T hT => (heavy S hS T (mem_partials.2 hT)).trans e.ge
    obtain ⟨y, hy⟩ := ne
    have hy0 : 0 < w y := (mem_marked.1 (hY hy)).1
    have h1 := single_le_sum (f := fun v => w v * if 0 < w v then (load G row w Y v : ℝ) else 0)
      (fun v _ => mul_nonneg (w0 v) (by split_ifs <;> positivity)) (mem_univ y)
    simp only [ite_eq_left hy0, load_of_mem hY partialY hy, Nat.cast_one, mul_one] at h1
    simp only [mul_ite, mul_zero, ← sum_filter] at h
    simp only [mul_ite, mul_zero, ← sum_filter] at h1
    linarith

open scoped Classical in
/-- Counting the conflicts. Let every `y ∈ Y` have a label `a y` such that the labels in conflict
with `y` or with `a y` have weight at most `s y`. Let the labels of `U` be in conflict with no
`y ∈ Y`, but with some `a y`. Then the weights of the labels in conflict with the `y ∈ Y`, together
with the weight of `U`, are at most `∑ y ∈ Y, s y`. -/
theorem sum_conflicts_le {a : V → V} {s : V → ℝ} {U : Finset V} (hp : ∀ v, 0 ≤ p v)
    (cap : ∀ y ∈ Y, ∑ v with G.Adj y v ∨ G.Adj (a y) v, p v ≤ s y)
    (free : ∀ v ∈ U, ∀ y ∈ Y, ¬G.Adj v y) (dom : ∀ v ∈ U, ∃ y ∈ Y, G.Adj v (a y)) :
    ∑ v, p v * #{y ∈ Y | G.Adj v y} + ∑ v ∈ U, p v ≤ ∑ y ∈ Y, s y := by
  -- choose one `y` for every value of `a`
  let t : V → V := fun b => if h : ∃ y ∈ Y, a y = b then h.choose else b
  have ht : ∀ y ∈ Y, t (a y) ∈ Y ∧ a (t (a y)) = a y := by
    intro y hy
    have h : ∃ y' ∈ Y, a y' = a y := ⟨y, hy, rfl⟩
    simp only [t, dite_eq_left h]
    exact h.choose_spec
  have h1 : ∑ v, p v * #{y ∈ Y | G.Adj v y} = ∑ y ∈ Y, ∑ v with G.Adj y v, p v := by
    simp only [card_filter, Nat.cast_sum, mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
    simp [G.adj_comm]
  have h2 : ∑ v ∈ U, p v ≤ ∑ y ∈ Y with t (a y) = y, ∑ v with G.Adj (a y) v ∧ ¬G.Adj y v, p v := by
    simp only [sum_filter (s := univ)]
    rw [sum_comm]
    refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      fun v _ _ => sum_nonneg fun y _ => by split_ifs; exacts [hp v, le_rfl])
    obtain ⟨y, hy, hvy⟩ := dom v hv
    obtain ⟨hy', e⟩ := ht y hy
    refine le_trans ?_ (single_le_sum (f := fun y => if G.Adj (a y) v ∧ ¬G.Adj y v then p v else 0)
      (fun y _ => by split_ifs; exacts [hp v, le_rfl])
      (mem_filter.2 ⟨hy', by rw [e]⟩ : t (a y) ∈ Y.filter fun y => t (a y) = y))
    rw [ite_eq_left ⟨by rw [e]; exact hvy.symm, fun h => free v hv _ hy' h.symm⟩]
  rw [h1]
  refine (add_le_add_right h2 _).trans ?_
  rw [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun y hy => le_trans ?_ (cap y hy)
  have e : ∑ v with G.Adj y v ∨ G.Adj (a y) v, p v =
      ∑ v with G.Adj y v, p v + ∑ v with G.Adj (a y) v ∧ ¬G.Adj y v, p v := by
    rw [← sum_union (disjoint_filter.2 fun v _ h h' => h'.2 h), ← filter_or]
    refine sum_congr (filter_congr fun v _ => ?_) fun _ _ => rfl
    tauto
  rw [e]
  have : 0 ≤ ∑ v with G.Adj (a y) v ∧ ¬G.Adj y v, p v := sum_nonneg fun v _ => hp v
  split_ifs <;> linarith

open scoped Classical in
/-- The sum `∑ v, p v * load v`, written with conflicts and loose labels. -/
theorem sum_load_mul_le (hp : ∀ v, 0 ≤ p v) : ∑ v with 0 < w v, p v * load G row w Y v ≤
    ∑ v, p v * #{y ∈ Y | G.Adj v y} + ∑ v ∈ loose G row w Y, p v := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ =>
    mul_nonneg (hp v) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  simp only [load, Nat.cast_add, mul_add, sum_add_distrib, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, mul_ite, mul_one, mul_zero]
  rw [sum_ite_mem, univ_inter]

open scoped Classical in
/-- **Prescribed probabilities.** Let the weights `p ≥ 0` have sum at most `1` in every row, and let
the labels in conflict with `x` or with `y` have weight at most `1` whenever `x` and `y` are in
conflict and have positive weights. Then there is a random partial transversal that contains every
label `v` with probability `p v`. -/
theorem exists_law (hp : ∀ v, 0 ≤ p v) (rows : ∀ i, ∑ v with row v = i, p v ≤ 1)
    (union : ∀ x y, G.Adj x y → 0 < p x → 0 < p y → ∑ v with G.Adj x v ∨ G.Adj y v, p v ≤ 1) :
    ∃ μ, IsLaw (partials G row) μ ∧ ∀ v, marginal μ v = p v := by
  by_contra none
  obtain ⟨w, hw, noTransversal, light⟩ := exists_potential hp rows none
  obtain ⟨X, Y, a, hX, partialX, -, -, hYX, ne, center, dom⟩ :=
    exists_dominating (Q₀ := ∅) (fun i hi => exists_marked hi) noTransversal (empty_subset _)
      ⟨∅, empty_subset _, ⟨by simp, by simp⟩, by simp⟩
  have hY := hYX.trans hX
  have pos : ∀ v ∈ marked row w, 0 < p v := fun v hv => (mem_marked.1 hv).1.trans_le (hw v)
  refine (light Y hY (partialX.subset hYX) ne).not_ge ?_
  have count := sum_conflicts_le (U := loose G row w Y) (s := fun _ => 1) hp
    (fun y hy => union y (a y) (center y hy).2.2 (pos y (hY hy)) (pos _ (center y hy).1))
    (fun v hv => (mem_loose.1 hv).2.2) fun v hv => by
      obtain ⟨hvW, hrow, free⟩ := mem_loose.1 hv
      obtain ⟨y, hy, h⟩ := dom v hvW hrow
      exact ⟨y, hy, h.resolve_left (free y hy)⟩
  rw [sum_const, nsmul_eq_mul, mul_one] at count
  exact (sum_load_mul_le hp).trans count

end Prescribed

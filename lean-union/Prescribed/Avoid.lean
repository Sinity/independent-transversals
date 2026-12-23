module

public import Prescribed.TopologicalHall
public import Prescribed.SmallRows

/-!
# Transversals that avoid a small set of labels

Suppose that at most `min (size x) (size y)` labels are in conflict with `x` or with `y` whenever
`x` and `y` are in conflict. Give every label `v` the weight `1 / size v`. We show that a set `Z`
of labels of weight more than `k` fills size `k` in the independence complex, by removing the
conflicts one by one, those between labels of small rows first. When a conflict `x y` is removed,
let `m` be the smaller of the two row sizes. All labels still in conflict with `x` or with `y` lie
in rows of at least `m` labels, and there are at most `m` of them, so their weight is at most `1`.
By the topological Hall theorem, every set of labels whose shares in the rows have sum less than
`1` is avoided by an independent transversal.
-/

@[expose] public section

namespace Prescribed
open Finset IndependenceComplex

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] {row : V → ι}

open scoped Classical in
/-- A set of labels of weight more than `k` fills size `k`. -/
theorem fills_of_weight {k : ℕ} {G : SimpleGraph V} {Z : Finset V}
    (union : ∀ x ∈ Z, ∀ y ∈ Z, G.Adj x y →
      #{v ∈ Z | G.Adj x v ∨ G.Adj y v} ≤ min (size row x) (size row y))
    (weight : (k : ℝ) < ∑ v ∈ Z, (size row v : ℝ)⁻¹) : Fills G Z k := by
  -- induction on the number of (ordered) conflicts in `Z`
  induction h : #{p ∈ Z ×ˢ Z | G.Adj p.1 p.2} using Nat.strong_induction_on generalizing k G Z with
  | _ N ih =>
  have ne : Z.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.1 h0, sum_empty] at weight
    exact weight.not_ge k.cast_nonneg
  obtain _ | k := k
  · exact Fills.zero ne
  obtain none | some := ({p ∈ Z ×ˢ Z | G.Adj p.1 p.2} : Finset (V × V)).eq_empty_or_nonempty
  · obtain ⟨x, hx⟩ := ne
    refine Fills.of_isolated hx (fun v hv hxv => ?_) _
    exact notMem_empty (x, v) (none ▸ mem_filter.2 ⟨mem_product.2 ⟨hx, hv⟩, hxv⟩)
  -- the conflict with the smallest row
  obtain ⟨⟨x, y⟩, hxy, least⟩ :=
    exists_min_image _ (fun p => min (size row p.1) (size row p.2)) some
  obtain ⟨hZ, hxy⟩ := mem_filter.1 hxy
  obtain ⟨hx, hy⟩ := mem_product.1 hZ
  dsimp only at hx hy hxy least
  refine Fills.of_edge hx hy hxy ?_ ?_
  · obtain ⟨H, hH⟩ : ∃ H, H = G.deleteEdges {s(x, y)} := ⟨_, rfl⟩
    have adj : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y) := by
      simp [hH, SimpleGraph.deleteEdges_adj]
    rw [← hH]
    refine ih _ ?_ (fun u hu v hv huv => (card_le_card fun t ht => ?_).trans
      (union u hu v hv ((adj u v).1 huv).1)) weight rfl
    · rw [← h]
      refine card_lt_card (ssubset_iff_of_subset (fun p hp => ?_) |>.2
        ⟨(x, y), mem_filter.2 ⟨hZ, hxy⟩, fun h' => ?_⟩)
      · exact mem_filter.2 ⟨(mem_filter.1 hp).1, ((adj _ _).1 (mem_filter.1 hp).2).1⟩
      · exact ((adj x y).1 (mem_filter.1 h').2).2 rfl
    · obtain ⟨ht, h'⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨ht, h'.imp (fun e => ((adj _ _).1 e).1) fun e => ((adj _ _).1 e).1⟩
  · have sub : ({v ∈ Z | ¬G.Adj x v ∧ ¬G.Adj y v} : Finset V) ⊆ Z := filter_subset _ _
    refine ih _ ?_ (fun u hu v hv huv => (card_le_card fun t ht => ?_).trans
      (union u (sub hu) v (sub hv) huv)) ?_ rfl
    · rw [← h]
      refine card_lt_card (ssubset_iff_of_subset (fun p hp => ?_) |>.2
        ⟨(x, y), mem_filter.2 ⟨hZ, hxy⟩, fun h' => ?_⟩)
      · obtain ⟨hp, e⟩ := mem_filter.1 hp
        obtain ⟨h1, h2⟩ := mem_product.1 hp
        exact mem_filter.2 ⟨mem_product.2 ⟨sub h1, sub h2⟩, e⟩
      · exact (mem_filter.1 (mem_product.1 (mem_filter.1 h').1).2).2.1 hxy
    · obtain ⟨ht, h'⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨sub ht, h'⟩
    · -- the removed labels have weight at most `1`
      set m := min (size row x) (size row y) with hm
      have m_pos : (0 : ℝ) < m := Nat.cast_pos.2 (lt_min (size_pos x) (size_pos y))
      have large : ∀ v ∈ Z, G.Adj x v ∨ G.Adj y v → m ≤ size row v := by
        rintro v hv (e | e)
        · exact (least (x, v) (mem_filter.2 ⟨mem_product.2 ⟨hx, hv⟩, e⟩)).trans (min_le_right _ _)
        · exact (least (y, v) (mem_filter.2 ⟨mem_product.2 ⟨hy, hv⟩, e⟩)).trans (min_le_right _ _)
      have removed : ∑ v ∈ Z with G.Adj x v ∨ G.Adj y v, (size row v : ℝ)⁻¹ ≤ 1 := by
        calc ∑ v ∈ Z with G.Adj x v ∨ G.Adj y v, (size row v : ℝ)⁻¹
            ≤ ∑ v ∈ Z with G.Adj x v ∨ G.Adj y v, (m : ℝ)⁻¹ := by
              refine sum_le_sum fun v hv => ?_
              obtain ⟨hv, e⟩ := mem_filter.1 hv
              exact inv_anti₀ m_pos (Nat.cast_le.2 (large v hv e))
          _ ≤ m * (m : ℝ)⁻¹ := by
              rw [sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (union x hx y hy hxy))
                (inv_nonneg.2 m_pos.le)
          _ = 1 := mul_inv_cancel₀ m_pos.ne'
      have split := sum_filter_add_sum_filter_not Z (fun v => G.Adj x v ∨ G.Adj y v)
        fun v => (size row v : ℝ)⁻¹
      simp only [not_or] at split
      push_cast at weight
      linarith

open scoped Classical in
/-- **Avoiding a small set.** Let `C` be a set of labels whose shares in the rows have sum less than
`1`. If every row has a label, then some independent transversal contains no label of `C`. -/
theorem exists_transversal_avoiding [Fintype ι] {G : SimpleGraph V}
    (union : ∀ x y, G.Adj x y → #{v | G.Adj x v ∨ G.Adj y v} ≤ min (size row x) (size row y))
    (rows : ∀ i, ∃ v, row v = i) {C : Finset V} (hC : ∑ v ∈ C, (size row v : ℝ)⁻¹ < 1) :
    ∃ S : Finset V, Disjoint S C ∧ (∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) ∧
      ∀ i, ∃! v, v ∈ S ∧ row v = i := by
  obtain ⟨S, hS, h⟩ := exists_transversal_of_fills (G := G) (Z := Cᶜ) (row := row) fun J k hJ => by
    refine fills_of_weight
      (fun x _ y _ hxy => (card_le_card fun v hv => ?_).trans (union x y hxy)) ?_
    · exact mem_filter.2 ⟨mem_univ v, (mem_filter.1 hv).2⟩
    have rowSum : ∑ v with row v ∈ J, (size row v : ℝ)⁻¹ = k + 1 := by
      have one : ∀ i ∈ J, ∑ v with row v = i, (size row v : ℝ)⁻¹ = 1 := by
        intro i _
        obtain ⟨u, rfl⟩ := rows i
        rw [sum_congr rfl fun v hv => by rw [size_congr (mem_filter.1 hv).2], sum_const,
          nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (size_pos u).ne')
      rw [← sum_fiberwise_of_maps_to (t := J) (g := row) fun v hv => (mem_filter.1 hv).2]
      have : ∀ i ∈ J, ∑ v ∈ ({v | row v ∈ J} : Finset V) with row v = i, (size row v : ℝ)⁻¹ = 1 :=
        fun i hi => by
          rw [filter_filter, ← one i hi]
          refine sum_congr (filter_congr fun v _ => ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩)
            fun _ _ => rfl
      rw [sum_congr rfl this, sum_const, hJ, nsmul_eq_mul, mul_one]
      push_cast
      rfl
    have split := sum_filter_add_sum_filter_not ({v | row v ∈ J} : Finset V) (fun v => v ∈ C)
      fun v => (size row v : ℝ)⁻¹
    have small : ∑ v ∈ ({v | row v ∈ J} : Finset V) with v ∈ C, (size row v : ℝ)⁻¹ ≤
        ∑ v ∈ C, (size row v : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (fun v hv => (mem_filter.1 hv).2) fun v _ _ => by positivity
    have e : ({v ∈ Cᶜ | row v ∈ J} : Finset V) =
        ({v | row v ∈ J} : Finset V).filter fun v => ¬v ∈ C := by
      ext v
      simp [and_comm]
    rw [e]
    linarith
  exact ⟨S, disjoint_left.2 fun v hv => mem_compl.1 (hS hv), h⟩

open scoped Classical in
/-- Half of the uniform probabilities: some random partial transversal contains every label `v` with
probability `1 / (2 size v)`. -/
theorem exists_law_half {G : SimpleGraph V}
    (union : ∀ x y, G.Adj x y → #{v | G.Adj x v ∨ G.Adj y v} ≤ min (size row x) (size row y)) :
    ∃ μ, IsLaw (partials G row) μ ∧ ∀ v, marginal μ v = (size row v : ℝ)⁻¹ / 2 := by
  have p0 : ∀ v, 0 ≤ (size row v : ℝ)⁻¹ := fun v => by positivity
  -- the labels in conflict with one label have weight at most `1`
  have one : ∀ x, ∑ v with G.Adj x v, (size row v : ℝ)⁻¹ ≤ 1 := by
    intro x
    obtain h | ne := ({v | G.Adj x v} : Finset V).eq_empty_or_nonempty
    · rw [h, sum_empty]
      exact zero_le_one
    have pos : (0 : ℝ) < #{v | G.Adj x v} := Nat.cast_pos.2 (card_pos.2 ne)
    calc ∑ v with G.Adj x v, (size row v : ℝ)⁻¹
        ≤ ∑ v with G.Adj x v, (#{v | G.Adj x v} : ℝ)⁻¹ := by
          refine sum_le_sum fun v hv => inv_anti₀ pos (Nat.cast_le.2 ?_)
          exact (card_le_card fun u hu => mem_filter.2 ⟨mem_univ u, .inl (mem_filter.1 hu).2⟩).trans
            ((union x v (mem_filter.1 hv).2).trans (min_le_right _ _))
      _ = 1 := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_inv_cancel₀ pos.ne'
  refine exists_law (fun v => div_nonneg (p0 v) two_pos.le) (fun i => ?_) fun x y _ _ _ => ?_
  · rw [← sum_div]
    linarith [sum_inv_size_le (row := row) i]
  · have h1 : ∑ v with G.Adj x v ∨ G.Adj y v, (size row v : ℝ)⁻¹ ≤
        ∑ v with G.Adj x v, (size row v : ℝ)⁻¹ + ∑ v with G.Adj y v, (size row v : ℝ)⁻¹ := by
      rw [filter_or, ← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun v _ => p0 v)
    rw [← sum_div]
    linarith [one x, one y]

end Prescribed

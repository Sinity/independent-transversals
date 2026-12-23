module

public import OneFreeRow.Tree
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Components of the row graph

The weighted count is a product over sets of rows without conflicts between them. So each component
of the row graph can be treated on its own, and the bound for forests applies to every tree among
them.
-/

public section

namespace OneFreeRow

open Finset

variable {R V : Type*} [Fintype R] [Fintype V] [DecidableEq R] {K : R → V → R → V → Prop}
  {A B : Finset R} {u : V → ℝ}

omit [DecidableEq R] in
/-- The products of the masses of all choices have the sum `1`. -/
private theorem sum_prod_eq_one (hu : ∑ v, u v = 1) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∑ z : ι → V, ∏ i, u (z i) = 1 := by
  have h := prod_univ_sum (fun _ : ι ↦ (univ : Finset V)) fun _ v ↦ u v
  simp only [hu, prod_const_one, Fintype.piFinset_univ] at h
  exact h.symm

theorem total_empty (hu : ∑ v, u v = 1) : total K ∅ (fun _ v ↦ u v) = 1 := by
  unfold total
  simp only [notMem_empty, false_implies, implies_true, ite_true, mul_one]
  exact sum_prod_eq_one hu R

open scoped Classical in
/-- **Two sets of rows without conflicts between them.** Two choices exchange their labels in the
rows outside `A`. -/
theorem total_union (hAB : Disjoint A B)
    (hno : ∀ r ∈ A, ∀ s ∈ B, ∀ v w, ¬ K r v s w ∧ ¬ K s w r v) (hu : ∑ v, u v = 1)
    (q : R → V → ℝ) :
    total K (A ∪ B) (fun r v ↦ if r ∈ A ∪ B then q r v else u v)
      = total K A (fun r v ↦ if r ∈ A then q r v else u v)
        * total K B (fun r v ↦ if r ∈ B then q r v else u v) := by
  let t : Finset R → (R → V) → ℝ := fun C x ↦
    (∏ r, if r ∈ C then q r (x r) else u (x r)) *
      if ∀ r ∈ C, ∀ s ∈ C, ¬ K r (x r) s (x s) then 1 else 0
  have ht : ∀ C, total K C (fun r v ↦ if r ∈ C then q r v else u v) = ∑ x, t C x := by
    intro C
    unfold total
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [t]
  let e : (R → V) × (R → V) → (R → V) × (R → V) := fun p ↦
    (A.piecewise p.1 p.2, A.piecewise p.2 p.1)
  have he : Function.Involutive e := by
    intro p
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_) <;>
      by_cases h : r ∈ A <;> simp [e, h]
  have hB : ∀ r ∈ B, r ∉ A := fun r hr hr' ↦ disjoint_left.mp hAB hr' hr
  have key : ∀ p : (R → V) × (R → V),
      t (A ∪ B) p.1 * ∏ r, u (p.2 r) = t A (e p).1 * t B (e p).2 := by
    rintro ⟨x, z⟩
    have h1 : (∏ r, if r ∈ A ∪ B then q r (x r) else u (x r)) * ∏ r, u (z r)
        = (∏ r, if r ∈ A then q r (A.piecewise x z r) else u (A.piecewise x z r))
          * ∏ r, if r ∈ B then q r (A.piecewise z x r) else u (A.piecewise z x r) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun r _ ↦ ?_
      by_cases h : r ∈ A
      · have h' : r ∉ B := fun h' ↦ hB r h' h
        simp [h, h']
      · by_cases h' : r ∈ B <;> simp [h, h', mul_comm]
    have h2 : (∀ r ∈ A ∪ B, ∀ s ∈ A ∪ B, ¬ K r (x r) s (x s)) ↔
        (∀ r ∈ A, ∀ s ∈ A, ¬ K r (A.piecewise x z r) s (A.piecewise x z s)) ∧
          ∀ r ∈ B, ∀ s ∈ B, ¬ K r (A.piecewise z x r) s (A.piecewise z x s) := by
      constructor
      · refine fun h ↦ ⟨fun r hr s hs ↦ ?_, fun r hr s hs ↦ ?_⟩
        · rw [piecewise_eq_of_mem _ _ _ hr, piecewise_eq_of_mem _ _ _ hs]
          exact h r (mem_union_left _ hr) s (mem_union_left _ hs)
        · rw [piecewise_eq_of_notMem _ _ _ (hB r hr), piecewise_eq_of_notMem _ _ _ (hB s hs)]
          exact h r (mem_union_right _ hr) s (mem_union_right _ hs)
      · rintro ⟨h, h'⟩ r hr s hs
        rcases mem_union.mp hr with hr | hr <;> rcases mem_union.mp hs with hs | hs
        · have := h r hr s hs
          rwa [piecewise_eq_of_mem _ _ _ hr, piecewise_eq_of_mem _ _ _ hs] at this
        · exact (hno r hr s hs _ _).1
        · exact (hno s hs r hr _ _).2
        · have := h' r hr s hs
          rwa [piecewise_eq_of_notMem _ _ _ (hB r hr),
            piecewise_eq_of_notMem _ _ _ (hB s hs)] at this
    simp only [t, e]
    by_cases hx : ∀ r ∈ A ∪ B, ∀ s ∈ A ∪ B, ¬ K r (x r) s (x s)
    · rw [ite_eq_left hx, ite_eq_left (h2.mp hx).1, ite_eq_left (h2.mp hx).2, mul_one, mul_one,
        mul_one]
      exact h1
    · rw [ite_eq_right hx, mul_zero, zero_mul]
      by_cases hx' : ∀ r ∈ A, ∀ s ∈ A, ¬ K r (A.piecewise x z r) s (A.piecewise x z s)
      · rw [ite_eq_right fun h ↦ hx (h2.mpr ⟨hx', h⟩), mul_zero, mul_zero]
      · rw [ite_eq_right hx', mul_zero, zero_mul]
  rw [ht, ht, ht]
  calc ∑ x, t (A ∪ B) x
      = ∑ p : (R → V) × (R → V), t (A ∪ B) p.1 * ∏ r, u (p.2 r) := by
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum, sum_prod_eq_one hu R, mul_one]
    _ = ∑ p, t A (e p).1 * t B (e p).2 := sum_congr rfl fun p _ ↦ key p
    _ = ∑ p : (R → V) × (R → V), t A p.1 * t B p.2 :=
        Equiv.sum_comp he.toPerm fun p ↦ t A p.1 * t B p.2
    _ = (∑ x, t A x) * ∑ x, t B x := by rw [Fintype.sum_prod_type, sum_mul_sum]

private theorem total_eq_prod {ι : Type*} [DecidableEq ι] (c : R → ι)
    (hc : ∀ {r v s w}, K r v s w → c r = c s) (hu : ∑ v, u v = 1) (q : R → V → ℝ)
    (I : Finset ι) :
    total K {r | c r ∈ I} (fun r v ↦ if r ∈ ({r | c r ∈ I} : Finset R) then q r v else u v)
      = ∏ i ∈ I, total K {r | c r = i}
        fun r v ↦ if r ∈ ({r | c r = i} : Finset R) then q r v else u v := by
  induction I using Finset.induction_on with
  | empty =>
    have h : ({r | c r ∈ (∅ : Finset ι)} : Finset R) = ∅ := by simp
    rw [h, prod_empty, ← total_empty (K := K) hu]
    simp only [notMem_empty, ite_false]
  | insert i I hi ih =>
    have h : univ.filter (c · ∈ insert i I) = univ.filter (c · = i) ∪ univ.filter (c · ∈ I) := by
      ext r; simp
    rw [prod_insert hi, ← ih, h]
    refine total_union ?_ ?_ hu q
    · refine disjoint_left.mpr fun r hr hr' ↦ hi ?_
      rw [mem_filter_univ] at hr hr'
      exact hr ▸ hr'
    · intro r hr s hs v w
      rw [mem_filter_univ] at hr hs
      have hne : c r ≠ c s := fun h ↦ hi (by rw [← hr, h]; exact hs)
      exact ⟨fun h ↦ hne (hc h), fun h ↦ hne (hc h).symm⟩

/-- The count is the product of the counts for the parts of a partition without conflicts between
different parts. -/
theorem total_univ_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (c : R → ι)
    (hc : ∀ {r v s w}, K r v s w → c r = c s) (hu : ∑ v, u v = 1) (q : R → V → ℝ) :
    total K univ q = ∏ i, total K {r | c r = i}
      fun r v ↦ if r ∈ ({r | c r = i} : Finset R) then q r v else u v := by
  rw [← total_eq_prod c hc hu q univ]
  simp only [mem_univ, filter_true, ite_true]

open scoped Classical in
/-- The count for a set `A` of rows, as a sum over the choices for these rows only. -/
theorem total_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ A) (hu : ∑ v, u v = 1)
    (q : R → V → ℝ) :
    total K A (fun r v ↦ if r ∈ A then q r v else u v)
      = ∑ y : ι → V, (∏ i, q (e i) (y i)) *
          if ∀ i j, ¬ K (e i) (y i) (e j) (y j) then 1 else 0 := by
  unfold total
  rw [← (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ V).symm.sum_comp, Fintype.sum_prod_type,
    ← (Equiv.arrowCongr e (Equiv.refl V)).sum_comp]
  refine sum_congr rfl fun y _ ↦ ?_
  have hterm : ∀ z : {r // r ∉ A} → V, ∀ x : R → V,
      x = (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ V).symm
        (Equiv.arrowCongr e (Equiv.refl V) y, z) →
      ((∏ r, if r ∈ A then q r (x r) else u (x r)) *
          if ∀ r ∈ A, ∀ s ∈ A, ¬ K r (x r) s (x s) then (1 : ℝ) else 0)
        = ((∏ i, q (e i) (y i)) * if ∀ i j, ¬ K (e i) (y i) (e j) (y j) then 1 else 0)
          * ∏ r, u (z r) := by
    intro z x hx
    have hin : ∀ i, x (e i) = y i := by
      intro i
      rw [hx]
      simp [Equiv.piEquivPiSubtypeProd, Equiv.arrowCongr]
    have hout : ∀ r : {r // r ∉ A}, x r = z r := by
      intro r
      rw [hx]
      simp [Equiv.piEquivPiSubtypeProd, r.2]
    have h1 : (∏ r, if r ∈ A then q r (x r) else u (x r))
        = (∏ i, q (e i) (y i)) * ∏ r, u (z r) := by
      rw [← prod_mul_prod_compl A, ← prod_coe_sort A, ← e.prod_comp,
        prod_subtype Aᶜ (p := (· ∉ A)) fun r ↦ mem_compl]
      congr 1
      · exact prod_congr rfl fun i _ ↦ by rw [ite_eq_left (e i).2, hin]
      · exact prod_congr rfl fun r _ ↦ by rw [ite_eq_right r.2, hout]
    have h2 : (∀ r ∈ A, ∀ s ∈ A, ¬ K r (x r) s (x s)) ↔
        ∀ i j, ¬ K (e i) (y i) (e j) (y j) := by
      constructor
      · intro h i j
        have := h _ (e i).2 _ (e j).2
        rwa [hin, hin] at this
      · intro h r hr s hs
        have := h (e.symm ⟨r, hr⟩) (e.symm ⟨s, hs⟩)
        rwa [← hin, ← hin, e.apply_symm_apply, e.apply_symm_apply] at this
    rw [h1]
    by_cases h : ∀ i j, ¬ K (e i) (y i) (e j) (y j)
    · rw [ite_eq_left h, ite_eq_left (h2.mpr h)]; ring
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (h2.mp h')]; ring
  calc _ = ∑ z : {r // r ∉ A} → V, ((∏ i, q (e i) (y i)) *
        if ∀ i j, ¬ K (e i) (y i) (e j) (y j) then 1 else 0) * ∏ r, u (z r) :=
        sum_congr rfl fun z _ ↦ hterm z _ rfl
    _ = _ := by rw [← mul_sum, sum_prod_eq_one hu, mul_one]

/-! ### Trees -/

omit [Fintype R] [DecidableEq R] in
/-- The edges inside a set of vertices form a forest if the induced graph is a forest. -/
private theorem isAcyclic_of_induce {H : SimpleGraph R} {s : Set R} (hs : (H.induce s).IsAcyclic)
    {H' : SimpleGraph R} (hle : H' ≤ H) (hH' : ∀ {a b}, H'.Adj a b → a ∈ s) : H'.IsAcyclic := by
  intro v c hc
  have hsup : ∀ x ∈ c.support, x ∈ s := fun x hx ↦ by
    obtain ⟨y, -, hy⟩ := SimpleGraph.adj_of_mem_walk_support c hc.not_nil hx
    exact hH' hy
  have hs' : (H'.induce s).IsAcyclic := hs.anti fun a b h ↦ hle h
  refine hs' (c.induce s hsup) (SimpleGraph.Walk.IsCycle.of_map
    (f := (SimpleGraph.Embedding.induce s).toHom) ?_)
  rw [SimpleGraph.Walk.map_induce]
  exact hc

namespace Rows

variable {S : Rows R V}

/-- **Trees after deletions.** The bound for forests, for one component. -/
theorem Valid.two_sub_le_total_of_component (h : S.Valid K A) {H : SimpleGraph R}
    (hH : (H.induce (A : Set R)).IsAcyclic) (hK : ∀ {r v s w}, K r v s w → K s w r v)
    (hKH : ∀ {r v s w}, K r v s w → H.Adj r s) (hu0 : ∀ v, 0 ≤ u v) (hu : ∑ v, u v = 1)
    (hplain : ∀ r, S.Plain r) (h0 : A.Nonempty) (h2 : #A ≠ 2) :
    2 - ∑ r ∈ A, S.deficit r ≤ total K A (S.density A u) := by
  -- Conflicts outside `A` do not matter.
  let K' : R → V → R → V → Prop := fun r v s w ↦ r ∈ A ∧ s ∈ A ∧ K r v s w
  let H' : SimpleGraph R :=
    { Adj := fun r s ↦ r ∈ A ∧ s ∈ A ∧ H.Adj r s
      symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.2.2.ne rfl⟩ }
  have htotal : ∀ q, total K' A q = total K A q := by
    intro q
    unfold total
    refine sum_congr rfl fun x _ ↦ ?_
    have hiff : (∀ r ∈ A, ∀ s ∈ A, ¬ K' r (x r) s (x s)) ↔
        ∀ r ∈ A, ∀ s ∈ A, ¬ K r (x r) s (x s) :=
      ⟨fun h r hr s hs h' ↦ h r hr s hs ⟨hr, hs, h'⟩, fun h r hr s hs h' ↦ h r hr s hs h'.2.2⟩
    by_cases hx : ∀ r ∈ A, ∀ s ∈ A, ¬ K r (x r) s (x s)
    · rw [ite_eq_left hx, ite_eq_left (hiff.mpr hx)]
    · rw [ite_eq_right hx, ite_eq_right fun h ↦ hx (hiff.mp h)]
  have hnbr : ∀ r v s, S.nbr K' r v s ≤ S.nbr K r v s := by
    intro r v s
    refine sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (h.m_nonneg s w)
    unfold free
    by_cases hx : K r v s w
    · rw [ite_eq_left hx]; split_ifs <;> norm_num
    · rw [ite_eq_right hx, ite_eq_right fun h ↦ hx h.2.2]
  have h' : S.Valid K' A :=
    ⟨h.m_nonneg, h.g_nonneg, h.ρ_nonneg, h.a_nonneg, h.mass_le,
      fun r hr v ↦ (add_le_add_right (sum_le_sum fun s _ ↦ hnbr r v s) _).trans (h.budget r hr v),
      h.kind, h.sum_deficit_le⟩
  have hcard := h0.card_pos
  rw [← htotal]
  exact Valid.two_sub_le_total (H := H') (isAcyclic_of_induce hH (fun _ _ h ↦ h.2.2) fun h ↦ h.1)
    (fun h ↦ ⟨h.2.1, h.1, hK h.2.2⟩) (fun h ↦ ⟨h.1, h.2.1, hKH h.2.2⟩) hu0 hu (#A - 1) S A
    (by lia) h' (fun _ r _ ↦ .inl (hplain r)) fun h ↦ by lia

end Rows

end OneFreeRow

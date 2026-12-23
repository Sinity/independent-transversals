module

public import Catalogue
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Independent transversals of arbitrary finite rows

The counting theorems are stated for graphs on `Fin n × Fin (2 * d)`. Here the rows are finite sets
`S i` of at least `2 * d` elements of any types, and conflicts are given by a relation.
-/

namespace LocalLemma
open Finset
open OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical

variable {ι : Type*} [Fintype ι] {Λ : ι → Type*} (K : ∀ i j, Λ i → Λ j → Prop)

/-- A lower bound for all graphs of maximum degree at most `d` on `Fin n × Fin (2 * d)`, with
at most `r` neighbours of a label in any other row, holds for all rows of at least `2 * d`
elements. -/
theorem count_of_rows_sparse (hK : ∀ i j x y, K i j x y → K j i y x) {d r : ℕ} {c : ℝ}
    (h : ∀ G : SimpleGraph (Fin (Fintype.card ι) × Fin (2 * d)), (∀ v, degree G v ≤ d) →
      (∀ v (j : Fin (Fintype.card ι)), j ≠ v.1 → #{x : Fin (2 * d) | G.Adj v (j, x)} ≤ r) →
      c ≤ transversalCount (Fintype.card ι) d G)
    (S : ∀ i, Finset (Λ i)) (hS : ∀ i, 2 * d ≤ #(S i))
    (hdeg : ∀ i, ∀ x ∈ S i, #{q ∈ univ.sigma S | q.1 ≠ i ∧ K i q.1 x q.2} ≤ d)
    (hrow : ∀ i, ∀ x ∈ S i, ∀ j, j ≠ i → #{y ∈ S j | K i j x y} ≤ r) :
    c ≤ #{f ∈ Fintype.piFinset S | ∀ i j, i ≠ j → ¬ K i j (f i) (f j)} := by
  have he : ∀ i, ∃ e : Fin (2 * d) → Λ i, Function.Injective e ∧ ∀ k, e k ∈ S i := fun i => by
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (hS i)
    refine ⟨fun k => ((T.equivFinOfCardEq hc).symm k : Λ i), fun a b hab => ?_, fun k => hT ?_⟩
    · exact (T.equivFinOfCardEq hc).symm.injective (Subtype.ext hab)
    · exact ((T.equivFinOfCardEq hc).symm k).2
  choose e hinj hmem using he
  let φ := Fintype.equivFin ι
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin (Fintype.card ι) × Fin (2 * d)), ∀ p q, G.Adj p q ↔
      p.1 ≠ q.1 ∧ K (φ.symm p.1) (φ.symm q.1) (e _ p.2) (e _ q.2) :=
    ⟨{ Adj := fun p q => p.1 ≠ q.1 ∧ K (φ.symm p.1) (φ.symm q.1) (e _ p.2) (e _ q.2)
       symm := ⟨fun _ _ h => ⟨h.1.symm, hK _ _ _ _ h.2⟩⟩
       loopless := ⟨fun _ h => h.1 rfl⟩ }, fun _ _ => Iff.rfl⟩
  refine (h G (fun v => ?_) fun v j hj => ?_).trans (Nat.cast_le.mpr ?_)
  · refine le_trans ?_ (hdeg (φ.symm v.1) (e _ v.2) (hmem _ _))
    unfold degree
    refine card_le_card_of_injOn (fun q => ⟨φ.symm q.1, e _ q.2⟩) (fun q hq => ?_) ?_
    · have hq' := (hG v q).mp (mem_filter.mp (mem_coe.mp hq)).2
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _, hmem _ _⟩,
        fun h => hq'.1 (φ.symm.injective h).symm, hq'.2⟩)
    · rintro ⟨a, x⟩ _ ⟨b, y⟩ _ hab
      obtain rfl : a = b := φ.symm.injective (congrArg Sigma.fst hab)
      exact Prod.ext rfl (hinj _ (eq_of_heq (Sigma.mk.inj hab).2))
  · refine le_trans ?_ (hrow (φ.symm v.1) (e _ v.2) (hmem _ _) (φ.symm j)
      fun h => hj (φ.symm.injective h))
    refine card_le_card_of_injOn (fun x => e _ x) (fun x hx => ?_) fun x _ y _ h => hinj _ h
    have hx' := (hG v (j, x)).mp (mem_filter.mp (mem_coe.mp hx)).2
    exact mem_coe.mpr (mem_filter.mpr ⟨hmem _ _, hx'.2⟩)
  · unfold transversalCount
    refine card_le_card_of_injOn (fun f i => e i (f (φ i))) (fun f hf => ?_) fun f _ g _ hfg => ?_
    · have hf' : ∀ a b, a ≠ b → ¬ G.Adj (a, f a) (b, f b) := (mem_filter.mp (mem_coe.mp hf)).2
      refine mem_coe.mpr (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => hmem _ _,
        fun i j hij hKij => ?_⟩)
      obtain ⟨a, rfl⟩ := φ.symm.surjective i
      obtain ⟨b, rfl⟩ := φ.symm.surjective j
      simp only [Equiv.apply_symm_apply] at hKij
      have hab : a ≠ b := fun h => hij (h ▸ rfl)
      exact hf' a b hab ((hG _ _).mpr ⟨hab, hKij⟩)
    · funext a
      have := hinj _ (congrFun hfg (φ.symm a))
      simpa using this

/-- A lower bound for all graphs of maximum degree at most `d` on `Fin n × Fin (2 * d)` holds for
all rows of at least `2 * d` elements. -/
theorem count_of_rows (hK : ∀ i j x y, K i j x y → K j i y x) {d : ℕ} {c : ℝ}
    (h : ∀ G : SimpleGraph (Fin (Fintype.card ι) × Fin (2 * d)), (∀ v, degree G v ≤ d) →
      c ≤ transversalCount (Fintype.card ι) d G)
    (S : ∀ i, Finset (Λ i)) (hS : ∀ i, 2 * d ≤ #(S i))
    (hdeg : ∀ i, ∀ x ∈ S i, #{q ∈ univ.sigma S | q.1 ≠ i ∧ K i q.1 x q.2} ≤ d) :
    c ≤ #{f ∈ Fintype.piFinset S | ∀ i j, i ≠ j → ¬ K i j (f i) (f j)} := by
  refine count_of_rows_sparse K hK (r := d) (fun G hG _ => h G hG) S hS hdeg fun i x hx j hj => ?_
  refine le_trans (card_le_card_of_injOn (fun y => ⟨j, y⟩) (fun y hy => ?_) ?_) (hdeg i x hx)
  · obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp hy)
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _, h1⟩, hj, h2⟩)
  · exact fun a _ b _ h => eq_of_heq (Sigma.mk.inj h).2

end LocalLemma

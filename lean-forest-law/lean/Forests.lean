import Forest
import WeightB

/-!
# Every row forest has a law with both energy bounds

`acyclic_law`: if the row graph on a nonempty set `A` of rows is acyclic, there is a density `F` on
`A`, supported on words without conflicts, bounded by `4^|A|`, with uniform rows, whose energy is at
most `1/2` for weights `≤ 2/(2-l)` of mean at most one and at most `0.6935` for weights `≤ W(2l)`.
-/

namespace Thick
open Finset Function
open scoped Classical
noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]

/-- weights at most `W(2l)` -/
def AdmB (_ l w : L → ℝ) : Prop := ∀ x, 0 ≤ l x ∧ 0 ≤ w x ∧ w x ≤ Wt (2 * l x)

theorem ruleB : Rule L (1387 / 2000) (AdmB (L := L)) where
  nonneg h x := (h x).2.1
  mono hl h x := ⟨(h x).1.trans (hl x), (h x).2.1,
    (h x).2.2.trans (Wt_mono (by linarith [(h x).1]) (by linarith [hl x]))⟩
  single {a l w} a0 a1 l0 l1 h := by
    have h1 : ∑ x, a x * w x ≤ ∑ x, a x * (1387 / 1000) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ((h x).2.2.trans ?_) (a0 x)
      have h2 : Wt (2 * l x) ≤ Wt 1 := Wt_mono (by linarith [l0 x]) (by linarith [l1 x])
      refine h2.trans (le_of_eq ?_)
      unfold Wt; norm_num
    rw [← sum_mul, a1] at h1
    linarith
  visible Λ P l V Z l0 lu hV hZ x := by
    have m0 : 0 ≤ (∑ y, Λ.β y * (P.f x y ^ 2 * Z y)) / 2 :=
      div_nonneg (sum_nonneg fun y _ => mul_nonneg (Λ.β0 y)
        (mul_nonneg (sq_nonneg _) (hZ y).2.1)) zero_le_two
    have hu := Λ.u0 x
    have m1 := P.visible_B (Z := Z) (fun y => (hZ y).2.2.trans (le_of_eq (by ring_nf))) x
    refine ⟨add_nonneg (l0 x) hu, mul_nonneg (hV x).2.1 m0, ?_⟩
    have w0 : 0 ≤ Wt (2 * l x) := (hV x).2.1.trans (hV x).2.2
    calc _ ≤ Wt (2 * l x) * Wt (2 * Λ.u x) := mul_le_mul (hV x).2.2 m1 m0 w0
      _ ≤ Wt (2 * l x + 2 * Λ.u x) := Wt_mul (by linarith [l0 x]) (by linarith)
          (by linarith [lu x])
      _ = _ := by rw [← mul_add]
  hidden Λ P Z hZ := by
    obtain ⟨θ, t0, t1, W, h1, h2, h3⟩ := P.hidden_B (fun y => (hZ y).2.1)
      (fun y => (hZ y).2.2.trans (le_of_eq (by ring_nf)))
    exact ⟨θ, t0, t1, W, fun x => ⟨Λ.u0 x, h1 x, h2 x⟩, h3⟩

namespace Sys
variable (S : Sys I L)

/-- two rows are joined if there is a conflict between them -/
def rowGraph : SimpleGraph I where
  Adj i j := ∃ x y, S.C i x j y
  symm := ⟨fun _ _ ⟨x, y, h⟩ => ⟨y, x, S.symm _ _ _ _ h⟩⟩
  loopless := ⟨fun _ ⟨x, y, h⟩ => S.irr _ x y h⟩

end Sys

/-- A finite acyclic graph on a nonempty set has a vertex with at most one neighbour. -/
lemma exists_leaf {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ v, ∀ a b, G.Adj v a → G.Adj v b → a = b := by
  by_contra hc
  push Not at hc
  have h2 : ∀ v, 2 ≤ G.degree v := fun v => by
    obtain ⟨a, b, ha, hb, hab⟩ := hc v
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_lt_card.2 ⟨a, by simpa using ha, b, by simpa using hb, hab⟩
  have h3 := G.sum_degrees_eq_twice_card_edges
  have h4 := hG.ncard_edgeSet_add_one_le_card
  have h5 : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [h5, Nat.card_eq_fintype_card] at h4
  have h6 : ∑ v : V, 2 ≤ ∑ v, G.degree v := sum_le_sum fun v _ => h2 v
  rw [h3] at h6
  simp only [sum_const, card_univ, smul_eq_mul] at h6
  omega

/-- An acyclic row graph on `A` allows the construction of `TreeLaw`. -/
theorem exists_treeLaw (S : Sys I L) : ∀ (n : ℕ) (A : Finset I), A.card = n + 1 →
    (S.rowGraph.induce (A : Set I)).IsAcyclic → ∃ F, TreeLaw S A F := by
  intro n
  induction n with
  | zero =>
    intro A hA _
    obtain ⟨i, rfl⟩ := card_eq_one.1 hA
    exact ⟨_, TreeLaw.one i⟩
  | succ n ih =>
    intro A hA hG
    have ne : A.Nonempty := card_pos.1 (by omega)
    have : Nonempty (A : Set I) := ne.to_subtype
    obtain ⟨⟨l, hl⟩, hleaf⟩ := exists_leaf _ hG
    have hl' : l ∈ A := hl
    have hB : (A.erase l).card = n + 1 := by rw [card_erase_of_mem hl', hA]; rfl
    have hGB : (S.rowGraph.induce ((A.erase l : Finset I) : Set I)).IsAcyclic := by
      refine hG.comap (RelHom.mk (fun i => ⟨i.1, mem_of_mem_erase i.2⟩) fun h => h) ?_
      intro a b hab
      have h := congrArg Subtype.val hab
      exact Subtype.ext h
    obtain ⟨F, hF⟩ := ih _ hB hGB
    have neB : (A.erase l).Nonempty := card_pos.1 (by omega)
    -- the neighbour of the leaf, or any other row
    obtain ⟨p, hp, hsep⟩ : ∃ p ∈ A.erase l, ∀ q ∈ A.erase l, q ≠ p → ∀ x y, ¬ S.C q x l y := by
      by_cases h : ∃ p ∈ A.erase l, S.rowGraph.Adj l p
      · obtain ⟨p, hp, hadj⟩ := h
        refine ⟨p, hp, fun q hq hqp x y hC => hqp ?_⟩
        have h1 := hleaf ⟨q, mem_of_mem_erase hq⟩ ⟨p, mem_of_mem_erase hp⟩
          ⟨y, x, S.symm _ _ _ _ hC⟩ hadj
        exact congrArg Subtype.val h1
      · obtain ⟨p, hp⟩ := neB
        exact ⟨p, hp, fun q hq _ x y hC => h ⟨q, hq, ⟨y, x, S.symm _ _ _ _ hC⟩⟩⟩
    obtain ⟨P⟩ := (S.link p l).exists_pot
    have h := TreeLaw.leaf hF p l hp (notMem_erase l A) hsep P
    rw [insert_erase hl'] at h
    exact ⟨_, h⟩

/-- **The law of a row forest**, as a density with respect to the product weight. -/
theorem acyclic_law (S : Sys I L) (A : Finset I) (hA : A.Nonempty)
    (hG : (S.rowGraph.induce (A : Set I)).IsAcyclic) :
    ∃ F : (I → L) → ℝ, Sys.Dep A F ∧ (∀ z, 0 ≤ F z) ∧ (∀ z, F z ≤ 4 ^ A.card) ∧
      (∀ z, F z ≠ 0 → ∀ i ∈ A, ∀ j ∈ A, ¬ S.C i (z i) j (z j)) ∧
      (∀ i ∈ A, ∀ y, S.M {i} F y = 1) ∧
      (∀ T ⊆ A, T.Nonempty → ∀ w : I → L → ℝ, (∀ r ∈ T, AdmA (S.α r) (S.free A r) (w r)) →
        S.en T F w ≤ 1 / 2) ∧
      (∀ T ⊆ A, T.Nonempty → ∀ w : I → L → ℝ, (∀ r ∈ T, AdmB (S.α r) (S.free A r) (w r)) →
        S.en T F w ≤ 1387 / 2000) := by
  obtain ⟨n, hn⟩ : ∃ n, A.card = n + 1 := ⟨A.card - 1, by have := card_pos.2 hA; omega⟩
  obtain ⟨F, hF⟩ := exists_treeLaw S n A hn hG
  exact ⟨F, hF.dep, hF.nonneg, hF.le, hF.indep, hF.marg, ruleA.bound hF, ruleB.bound hF⟩

end
end Thick

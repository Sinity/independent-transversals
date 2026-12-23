module

public import Transversals.Basic

@[expose] public section

/-! Counting unblocked vertices, and the full states of a family. -/
namespace Transversals
open Finset
open scoped Classical
noncomputable section

variable {n d : ℕ} {G : SimpleGraph (V n d)} {F : Finset (State n d)}

/-- Each vertex of D can block at most d vertices of the selected rows. -/
theorem uncovered_card (hG : Bounded G) (S : Finset (Fin n)) (D : State n d) :
    2 * d * S.card ≤ (uncovered G S D).card + d * D.card := by
  let N (w : V n d) := univ.filter (G.Adj w)
  have sub : S ×ˢ (univ : Finset (Fin (2*d))) ⊆ uncovered G S D ∪ D.biUnion N := by
    intro v hv
    by_cases he : Free G D v
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_product.mp hv).1, he⟩)
    · apply mem_union_right
      by_contra hn
      exact he fun w hw hvw =>
        hn (mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨mem_univ _, hvw.symm⟩⟩)
  have hN := card_biUnion_le_card_mul D N d (fun w _ => hG w)
  calc
    2 * d * S.card = (S ×ˢ (univ : Finset (Fin (2*d)))).card := by
      rw [card_product, card_univ, Fintype.card_fin, mul_comm]
    _ ≤ _ := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (hN.trans_eq (mul_comm _ _)) _))

theorem state_card (hF : Closed G F) {X : State n d} (hx : X ∈ F) : X.card ≤ n := by
  have hr : (rows X).card = X.card := card_image_of_injOn (hF.inj X hx)
  rw [← hr]
  simpa using card_le_card (subset_univ (rows X))

/-- The full states of F. -/
def full (F : Finset (State n d)) := F.filter fun X => X.card = n

end
end Transversals

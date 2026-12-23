module

public import Transversals.Obstruction
public import Transversals.Geometry

@[expose] public section

/-!
# A closed family contains a full transversal

The certificate of `obstruction` has at most twice the number of rows it involves, minus the number
of misses. Counting neighbours therefore leaves at least `d` vertices uncovered per miss.
-/

namespace Transversals
open Finset
open scoped Classical
noncomputable section
variable {n d : ℕ} {G : SimpleGraph (V n d)} {F : Finset (State n d)}

theorem uncovered_misses (hG : Bounded G) {S : Finset (Fin n)} {D : State n d}
    {m : ℕ} (h : D.card + m ≤ 2 * S.card) :
    m * d ≤ (uncovered G S D).card := by
  have h1 := uncovered_card hG S D
  have h2 := Nat.mul_le_mul_left d h
  nlinarith only [h1,h2]

/-- The all-marked case proves the existence theorem, starting even
from an empty partial transversal. -/
theorem full_exists (hd : 1 ≤ d) (hG : Bounded G) (hF : Closed G F)
    (h : F.Nonempty) : (full F).Nonempty := by
  obtain ⟨X,hx⟩ := h
  obtain ⟨Y,hy,_,S,U,T,_,_,small,empty⟩ := obstruction hF hx univ
  rw [inter_univ] at small
  have h0 : uncovered G S (U ∪ T) = ∅ := by
    ext v
    exact iff_of_false (fun hv => disjoint_left.mp empty (mem_univ v) hv) (notMem_empty v)
  have hle := uncovered_misses hG small
  rw [h0,card_empty] at hle
  have hcard := state_card hF hy
  have h1 := Nat.mul_le_mul_left (n-Y.card) hd
  exact ⟨Y,mem_filter.mpr ⟨hy,by omega⟩⟩

end
end Transversals

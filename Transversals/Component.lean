module

public import Transversals.Catalogue
public import Transversals.Geometry

@[expose] public section

/-! # Components of the independent transversals under changes in one row -/

namespace Transversals
open Finset
open scoped Classical
noncomputable section

variable {n d : ℕ}

/-- Reachability through full independent transversals. One step replaces
the label of one row, and may keep the same label. -/
inductive Joined (G : SimpleGraph (V n d)) (X : State n d) : State n d → Prop
  | start : X ∈ full (allStates G) → Joined G X X
  | move {Y : State n d} (v : V n d) :
      Joined G X Y → put Y v ∈ full (allStates G) → Joined G X (put Y v)

/-- The full independent transversals that can be reached from `X`. -/
def component (G : SimpleGraph (V n d)) (X : State n d) : Finset (State n d) :=
  (full (allStates G)).filter (Joined G X)

end
end Transversals

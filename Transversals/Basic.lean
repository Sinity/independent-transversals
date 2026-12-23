module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Partial transversals and closed families

A state records at most one choice in each row. A closed collection of
states allows a single choice to be replaced by any unblocked vertex.
-/

namespace Transversals

open Finset
open scoped Classical
noncomputable section

abbrev V (n d : ℕ) := Fin n × Fin (2 * d)
abbrev State (n d : ℕ) := Finset (V n d)

variable {n d : ℕ}

def rows (X : State n d) : Finset (Fin n) := X.image Prod.fst

def put (X : State n d) (v : V n d) : State n d :=
  insert v (X.filter fun w => w.1 ≠ v.1)

def Free (G : SimpleGraph (V n d)) (X : State n d) (v : V n d) : Prop :=
  ∀ w ∈ X, ¬G.Adj v w

structure Closed (G : SimpleGraph (V n d)) (F : Finset (State n d)) : Prop where
  inj : ∀ X ∈ F, Set.InjOn Prod.fst (X : Set (V n d))
  change : ∀ X ∈ F, ∀ v, Free G X v → put X v ∈ F

def Bounded (G : SimpleGraph (V n d)) : Prop :=
  ∀ v, (univ.filter (G.Adj v)).card ≤ d

def uncovered (G : SimpleGraph (V n d)) (S : Finset (Fin n)) (D : State n d) : State n d :=
  univ.filter fun v => v.1 ∈ S ∧ Free G D v

def bern {α : Type} [Fintype α] (p : ℝ) (P : Finset α) : ℝ :=
  p ^ P.card * (1-p) ^ (Fintype.card α - P.card)

def Reach (P X Y : State n d) : Prop := Y \ P ⊆ X

end
end Transversals

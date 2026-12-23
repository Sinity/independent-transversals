module

public import Transversals.SparseAPI
public import Mathlib.Combinatorics.SimpleGraph.Maps

@[expose] public section

/-! Independent sampling with replacement at a fixed terminal scale. -/
namespace Transversals.Sparse.Sample
open Finset Transversals.Batch
open scoped Classical
noncomputable section

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
def avoid (P : (ι → α) → Prop) (_ : Unit) (u : ι → α) : Prop := ¬P u
def restrictAvg (P : (ι → α) → Prop) (f : (ι → α) → ℝ) :=
  safeAvg (avoid P) univ f
def mass (P : (ι → α) → Prop) : ℝ := restrictAvg P (fun _ => 1)
def controlled (P : (ι → α) → Prop) (a : ℝ) := Control (avoid P) univ a

variable {n d D : ℕ}
abbrev Draw (n d D : ℕ) := V n D → Fin (2*d)
def point (u : Draw n d D) (i : V n D) : V n d := (i.1,u i)
def induced (G : SimpleGraph (V n d)) (u : Draw n d D) : SimpleGraph (V n D) :=
  G.comap (point u)

def toll (D : ℕ) : ℝ := 1 / (2000 * D)
def bound (D : ℕ) (L : ℝ) (r : Option (Fin n)) : ℝ :=
  match r with
  | none => 1001 * (D:ℝ)/1000
  | some _ => L

def within (r : Option (Fin n)) (i : V n D) : Prop := r = none ∨ r = some i.1

def Good (G : SimpleGraph (V n d)) (L : ℝ) (S : State n D) (u : Draw n d D) : Prop :=
  ∀ a ∈ S, ∀ r : Option (Fin n),
    ((S.filter fun i => within r i ∧ G.Adj (point u a) (point u i)).card : ℝ) ≤ bound D L r

def probe (G : SimpleGraph (V n d)) (a b : V n D) (v : V n d)
    (r : Option (Fin n)) (i : V n D) (x : Fin (2*d)) : ℝ :=
  if i ≠ a ∧ i ≠ b ∧ within r i ∧ G.Adj v (i.1,x) then 1 else 0

def alarm (G : SimpleGraph (V n d)) (L : ℝ) (a b : V n D) (u : Draw n d D) : Prop :=
  G.Adj (point u a) (point u b) ∧
  ∃ r ∈ ({none, some b.1} : Finset (Option (Fin n))),
     bound D L r - 1 < load (probe G a b (point u a) r) u

def prob (P : (ι → α) → Prop) : ℝ := avg fun u => if P u then 1 else 0

def risk (G : SimpleGraph (V n d)) (a b : V n D) : ℝ :=
  prob (fun u : Draw n d D => G.Adj (point u a) (point u b))

structure Size (D : ℕ) (L : ℝ) : Prop extends Scale D L where
  min : 4096 ≤ L
  le : L ≤ D
end
end Transversals.Sparse.Sample

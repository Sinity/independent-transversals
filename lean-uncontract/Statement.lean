module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# What a proof of the Buys–Kang–Ozeki conjecture may use: definitions and statements

This file has the definitions and the statements only. The proofs are in `Uncontract`, and
`Check.lean` puts the two together.

`V` is the finite set of labels, `ι` the finite set of rows, `row x` the row of the label `x`.
The edges of the graph `G` on `V` are the conflicts.
-/

@[expose] public section

open Finset Filter Topology
open scoped Classical

namespace Uncontract

section Definitions

variable {ι V : Type}

/-- A system: every row has `2 d` labels, conflicts are between different rows, and every label has
at most `d` conflicts. -/
structure IsSystem (row : V → ι) (d : ℕ) (G : SimpleGraph V) : Prop where
  size : ∀ i, {x | row x = i}.ncard = 2 * d
  rows : ∀ x y, G.Adj x y → row x ≠ row y
  degree : ∀ x, {y | G.Adj x y}.ncard ≤ d

/-- The number of conflicts between the rows `i` and `j`. -/
noncomputable def conflicts (row : V → ι) (G : SimpleGraph V) (i j : ι) : ℕ :=
  {p : V × V | row p.1 = i ∧ row p.2 = j ∧ G.Adj p.1 p.2}.ncard

/-- The conflict mass between the rows `i` and `j`. -/
noncomputable def mass (row : V → ι) (d : ℕ) (G : SimpleGraph V) (i j : ι) : ℝ :=
  conflicts row G i j / (d : ℝ) ^ 2

/-- A cut of the rows: `S` and its complement, neither of them empty. -/
def IsCut (S : Set ι) : Prop := S.Nonempty ∧ Sᶜ.Nonempty

/-- The number of conflicts that cross the cut `S`. -/
noncomputable def crossing (row : V → ι) (G : SimpleGraph V) (S : Set ι) : ℕ :=
  {p : V × V | row p.1 ∈ S ∧ row p.2 ∉ S ∧ G.Adj p.1 p.2}.ncard

/-- A cyclic order of the rows, given by the map from a row to the next one. -/
def IsCyclicOrder (next : Equiv.Perm ι) : Prop := next.IsCycleOn Set.univ

/-- Two rows are adjacent if there is a conflict between them. -/
def rowGraph (row : V → ι) (G : SimpleGraph V) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => ∃ x y, row x = i ∧ row y = j ∧ G.Adj x y

/-- Every label with a conflict has conflicts in at least two rows. -/
def TwoRows (row : V → ι) (G : SimpleGraph V) : Prop :=
  ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ row z ≠ row y

/-- `X` and `Y` are the shores of a complete link between the rows `A` and `B`: `d` labels of `A`,
each in conflict with the same `d` labels of `B`. -/
structure IsCompleteLink (row : V → ι) (d : ℕ) (G : SimpleGraph V) (A B : ι) (X Y : Finset V) :
    Prop where
  ne : A ≠ B
  left : (∀ x ∈ X, row x = A) ∧ #X = d
  right : (∀ y ∈ Y, row y = B) ∧ #Y = d
  complete : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y

variable [Fintype ι] [Fintype V]

/-- The transversals: one label from every row, no two of them in conflict. -/
noncomputable def transversals (row : V → ι) (G : SimpleGraph V) : Finset (ι → V) :=
  {T | (∀ i, row (T i) = i) ∧ ∀ i j, ¬ G.Adj (T i) (T j)}

/-- `Z(G; w) = d⁻ⁿ ∑_T ∏_{x ∈ T} w x`, where `n` is the number of rows. -/
noncomputable def Z (row : V → ι) (d : ℕ) (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  (∑ T ∈ transversals row G, ∏ i, w (T i)) / (d : ℝ) ^ Fintype.card ι

/-- The product over the rows of the geometric mean of `w` in the row. -/
noncomputable def geomMeans (row : V → ι) (d : ℕ) (w : V → ℝ) : ℝ :=
  ∏ i, (∏ x with row x = i, w x) ^ (1 / (2 * d) : ℝ)

/-- `C(G)`, the infimum of `Z(G; w) / ∏ (geometric mean of w in the row)` over all `w > 0`. -/
noncomputable def C (row : V → ι) (d : ℕ) (G : SimpleGraph V) : ℝ :=
  ⨅ w : {w : V → ℝ // ∀ x, 0 < w x}, Z row d G w / geomMeans row d w

/-- The rows after the contraction of a complete link: the row `B` is gone, and its remaining labels
have moved to `A`. -/
noncomputable def contractRow (row : V → ι) {A B : ι} (ne : A ≠ B) (X Y : Finset V)
    (x : {x // x ∉ X ∧ x ∉ Y}) : {i // i ≠ B} :=
  if h : row x = B then ⟨A, ne⟩ else ⟨row x, h⟩

/-- The contracted system: the labels outside the shores, with the old conflicts between
different new rows. -/
noncomputable def contract (row : V → ι) (G : SimpleGraph V) {A B : ι} (ne : A ≠ B)
    (X Y : Finset V) : SimpleGraph {x // x ∉ X ∧ x ∉ Y} where
  Adj x y := G.Adj x y ∧ contractRow row ne X Y x ≠ contractRow row ne X Y y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

end Definitions

/-- **Lemma 0.** A complete link contracts without loss. -/
def LemmaZero : Prop :=
  ∀ (ι V : Type) [Fintype ι] [Fintype V] (row : V → ι) (d : ℕ) (G : SimpleGraph V)
    (A B : ι) (X Y : Finset V), 0 < d → IsSystem row d G →
    ∀ link : IsCompleteLink row d G A B X Y,
      IsSystem (contractRow row link.ne X Y) d (contract row G link.ne X Y) ∧
      C row d G = C (contractRow row link.ne X Y) d (contract row G link.ne X Y)

/-- **Theorem 2.** No surplus for `C`. For `n = 2 ^ k` rows, `k ≥ 2`, `2 ^ (k - 1) ∣ d`,
there is a `d`-regular system with `C(G) = 2`, at least `d²` conflicts across every cut (hence at
least `4 d - 3`, and exactly `8` across the least cut if `d = 2`), at least `n / 2` consecutive pairs
of rows of mass at most `1 / 2` in every cyclic order, and more than `2 e ^ (0.093 n) d ^ n`
transversals. -/
def TheoremTwo : Prop :=
  ∀ k d : ℕ, 2 ≤ k → 0 < d → 2 ^ (k - 1) ∣ d →
    ∃ (ι V : Type) (_ : Fintype ι) (_ : Fintype V) (row : V → ι) (G : SimpleGraph V),
      Fintype.card ι = 2 ^ k ∧
      IsSystem row d G ∧ (∀ x, {y | G.Adj x y}.ncard = d) ∧
      C row d G = 2 ∧
      (∀ S, IsCut S → d ^ 2 ≤ crossing row G S ∧ 4 * d ≤ crossing row G S + 3) ∧
      (d = 2 → IsLeast {c | ∃ S, IsCut S ∧ crossing row G S = c} 8) ∧
      (∀ next, IsCyclicOrder next →
        2 ^ k ≤ 2 * {i | mass row d G i (next i) ≤ 1 / 2}.ncard) ∧
      2 * Real.exp (0.093 * 2 ^ k) * (d : ℝ) ^ 2 ^ k < #(transversals row G)

/-- **Theorem 3.** At all `d` the reductions remove nothing. The labels of `G'` are `t` copies
`(x, 1), …, (x, t)` of every label `x` of `G`, in the row of `x`. -/
def TheoremThree : Prop :=
  ∀ (θ : ℕ → ℝ) (δ : ℝ), Tendsto (fun d : ℕ => θ d / (d : ℝ) ^ 2) atTop (𝓝 0) → 0 < δ →
  ∀ (ι V : Type) [Fintype ι] [Fintype V] (row : V → ι) (d : ℕ) (G : SimpleGraph V) (w : V → ℝ),
    IsSystem row d G → 3 ≤ Fintype.card ι → (rowGraph row G).Connected → (∀ x, 0 < w x) →
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∃ G' : SimpleGraph (V × Fin t),
      let row' : V × Fin t → ι := fun x => row x.1
      IsSystem row' (t * d) G' ∧
      TwoRows row' G' ∧ (¬ ∃ A B X Y, IsCompleteLink row' (t * d) G' A B X Y) ∧
      (∀ S, IsCut S → θ (t * d) ≤ crossing row' G' S) ∧
      (∀ i j, |mass row' (t * d) G' i j - mass row d G i j| ≤ δ) ∧
      Z row' (t * d) G' (fun x => w x.1) ≤ Z row d G w + δ

/-- Some cyclic order of the rows has conflict mass at least `1 - ε` between all consecutive rows. -/
def IsNearRing (ε : ℝ) {ι V : Type} (row : V → ι) (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ next, IsCyclicOrder next ∧ ∀ i, 1 - ε ≤ mass row d G i (next i)

/-- The surplus case: no cheap cut, no complete link, not `ε`-near a ring. -/
structure IsSurplusCase (θ : ℕ → ℝ) (ε : ℝ) {ι V : Type} (row : V → ι) (d : ℕ)
    (G : SimpleGraph V) : Prop where
  system : IsSystem row d G
  cuts : ∀ S, IsCut S → θ d ≤ crossing row G S
  links : ¬ ∃ A B X Y, IsCompleteLink row d G A B X Y
  ring : ¬ IsNearRing ε row d G

/-- **The consequence of Theorem 3**, for `N` and for `C`. If `N ≥ 2 d ^ n` holds in the surplus case
for all `d`, then it holds for every connected system with at least three rows that is not `ε'`-near
a ring, `ε' > ε`. The same is true of `C ≥ 2`. -/
def ConsequenceThree : Prop :=
  ∀ (θ : ℕ → ℝ) (ε ε' : ℝ), Tendsto (fun d : ℕ => θ d / (d : ℝ) ^ 2) atTop (𝓝 0) → ε < ε' →
    ((∀ (ι V : Type) [Fintype ι] [Fintype V] (row : V → ι) (d : ℕ) (G : SimpleGraph V),
        0 < d → 3 ≤ Fintype.card ι → IsSurplusCase θ ε row d G →
        2 * d ^ Fintype.card ι ≤ #(transversals row G)) →
      ∀ (ι V : Type) [Fintype ι] [Fintype V] (row : V → ι) (d : ℕ) (G : SimpleGraph V),
        IsSystem row d G → 3 ≤ Fintype.card ι → (rowGraph row G).Connected →
        ¬ IsNearRing ε' row d G → 2 * d ^ Fintype.card ι ≤ #(transversals row G)) ∧
    ((∀ (ι V : Type) [Fintype ι] [Fintype V] (row : V → ι) (d : ℕ) (G : SimpleGraph V),
        0 < d → 3 ≤ Fintype.card ι → IsSurplusCase θ ε row d G → 2 ≤ C row d G) →
      ∀ (ι V : Type) [Fintype ι] [Fintype V] (row : V → ι) (d : ℕ) (G : SimpleGraph V),
        IsSystem row d G → 3 ≤ Fintype.card ι → (rowGraph row G).Connected →
        ¬ IsNearRing ε' row d G → 2 ≤ C row d G)

/-- The systems of Theorem 4: (a) every label with a conflict has conflicts in at least two rows,
(b) every cut is crossed by at least `θ d` conflicts, (c') every cyclic order of the rows has two
consecutive rows with conflict mass at most `δ`. -/
structure IsThirdCase (θ : ℕ → ℝ) (δ : ℝ) {ι V : Type} (row : V → ι) (d : ℕ) (G : SimpleGraph V) :
    Prop where
  system : IsSystem row d G
  a : TwoRows row G
  b : ∀ S, IsCut S → θ d ≤ crossing row G S
  c' : ∀ next, IsCyclicOrder next → ∃ i, mass row d G i (next i) ≤ δ

/-- **Theorem 4, count.** If `N ≥ e ^ (-f n) d ^ n` holds for the systems of the third case, with
`f n / n → 0`, then `N ≥ d ^ n` holds for all systems. -/
def TheoremFour : Prop :=
  ∀ (θ f : ℕ → ℝ) (δ : ℝ), Tendsto (fun d : ℕ => θ d / (d : ℝ) ^ 2) atTop (𝓝 0) → 0 < δ →
    Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0) →
    (∀ (ι V : Type) [Fintype ι] [Fintype V] (row : V → ι) (d : ℕ) (G : SimpleGraph V),
      0 < d → 3 ≤ Fintype.card ι → IsThirdCase θ δ row d G →
      Real.exp (-f (Fintype.card ι)) * (d : ℝ) ^ Fintype.card ι ≤ #(transversals row G)) →
    ∀ (ι V : Type) [Fintype ι] [Fintype V] (row : V → ι) (d : ℕ) (G : SimpleGraph V),
      IsSystem row d G → d ^ Fintype.card ι ≤ #(transversals row G)

/-- **Theorem 4 with `C`.** The same with `C(G)` in place of `N / d ^ n`. -/
def TheoremFourC : Prop :=
  ∀ (θ f : ℕ → ℝ) (δ : ℝ), Tendsto (fun d : ℕ => θ d / (d : ℝ) ^ 2) atTop (𝓝 0) → 0 < δ →
    Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0) →
    (∀ (ι V : Type) [Fintype ι] [Fintype V] (row : V → ι) (d : ℕ) (G : SimpleGraph V),
      0 < d → 3 ≤ Fintype.card ι → IsThirdCase θ δ row d G →
      Real.exp (-f (Fintype.card ι)) ≤ C row d G) →
    ∀ (ι V : Type) [Fintype ι] [Fintype V] (row : V → ι) (d : ℕ) (G : SimpleGraph V),
      0 < d → IsSystem row d G → 1 ≤ C row d G

end Uncontract

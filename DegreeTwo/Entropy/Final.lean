module

public import DegreeTwo.Entropy.LayoutExists
public import DegreeTwo.Entropy.Cancel
public import DegreeTwo.Entropy.Row
public import DegreeTwo.Entropy.Atoms
public import DegreeTwo.Entropy.FeesCyc

@[expose] public section

/-!
# The entropy argument up to the finite inequalities

Every part of `Layout.Checks` is proved except the fields `hub` and `one`, the finite inequalities
of lemmas 16 and 17. They are the hypothesis `FiniteChecks` below, which
`DegreeTwo.Entropy.CoverFinal` proves. -/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
variable {R : Type} [Fintype R] {G : Graph R}

/-- The finite inequalities for the groups of a layout: the fields `hub` and `one` of
`Layout.Checks`. -/
structure Layout.Finite (L : Layout G) : Prop where
  hub : ∀ A ∈ hubs L, GROUP * RR * ((L.roots A).card * (legal G).card : ℕ) ≤ 4 * ∑ x ∈ legal G,
    L.hubScore x A
  one : ∀ v ∈ L.single, GROUP * RR * ((legal G).card : ℕ) ≤ 4 * ∑ x ∈ legal G, L.score x v

/-- The finite inequalities hold for every good layout. This is `finiteChecks` in
`DegreeTwo.Entropy.CoverFinal`. -/
def FiniteChecks : Prop :=
  ∀ (R : Type) [Fintype R] (G : Graph R), 13 ≤ Fintype.card R → ∀ L : Layout G, L.Good → L.Finite

theorem Layout.Good.checks {L : Layout G} (h : L.Good) (hsmall : ∀ m, 1 ≤ m →
    m < Fintype.card R → BoundAt m)
    (hf : L.Finite) : L.Checks where
  partition := h.partition
  notMem := h.T_not
  c_pos := L.c_pos
  weight := h.weight
  atom := h.atom
  restore := h.restore
  row := h.row
  cancel := fun _ hx => h.cancel hx
  fee := h.fee hsmall
  cycFee := h.cycFee hsmall
  hub := hf.hub
  one := hf.one

/-- The strict bound for reduced graphs with at least thirteen rows, given the finite
inequalities. -/
theorem largeStrict_of_finite (hf : FiniteChecks) : LargeStrict :=
  largeStrict_of_checks fun R _ G hn hsmall hred => by
    obtain ⟨L, hL⟩ := exists_good hred hn
    exact ⟨L, hL.checks hsmall (hf R G hn L hL)⟩

/-- The bound for every number of rows, given the finite inequalities. -/
theorem mainBound_of_finite (hf : FiniteChecks) : MainBound :=
  mainBound_of_largeStrict (largeStrict_of_finite hf)

end DegreeTwo.Entropy

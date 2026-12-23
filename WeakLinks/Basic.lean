module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card

/-!
# Weak links between blocks of rows

The rows form a finite type `R`, every row has the labels `Fin (2 * d)`, and `G` is a graph on the
pairs of a row and a label. The rows are divided into blocks: row `r` lies in block `b r`.

`WeakBound` is a lower bound for the number of independent transversals if all links between
different blocks are light. It is a statement, not a theorem of this project: the theorems that
use it have it as a premise.
-/

@[expose] public section

namespace WeakLinks

open Finset Real

variable {R B : Type} {d : ℕ}

/-- The number of neighbours of `v` in the other rows. -/
noncomputable def degree (G : SimpleGraph (R × Fin (2 * d))) (v : R × Fin (2 * d)) : ℕ :=
  {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard

/-- The number of neighbours of `v` in the row `s`. -/
noncomputable def linkDegree (G : SimpleGraph (R × Fin (2 * d))) (v : R × Fin (2 * d)) (s : R) :
    ℕ := {w : Fin (2 * d) | G.Adj v (s, w)}.ncard

/-- Every label of either row has at most `t` neighbours in the other. -/
def Light (G : SimpleGraph (R × Fin (2 * d))) (t : ℝ) (r s : R) : Prop :=
  (∀ v, (linkDegree G (r, v) s : ℝ) ≤ t) ∧ ∀ w, (linkDegree G (s, w) r : ℝ) ≤ t

/-- The number of neighbours of `v` outside its block. -/
noncomputable def outside (G : SimpleGraph (R × Fin (2 * d))) (b : R → B) (v : R × Fin (2 * d)) :
    ℕ := {u | b u.1 ≠ b v.1 ∧ G.Adj v u}.ncard

/-- The number of independent transversals. -/
noncomputable def count (G : SimpleGraph (R × Fin (2 * d))) : ℕ :=
  {x : R → Fin (2 * d) | ∀ r s, r ≠ s → ¬ G.Adj (r, x r) (s, x s)}.ncard

open scoped Classical in
/-- `ν` is a law on the choices of one label from each row of the block `β`. Every label has
probability `1 / (2 d)`, the density with respect to independent uniform choices is at most `F`, and
a choice of positive probability contains conflicts only on links that are light for `t`. -/
structure IsBlockLaw [Fintype R] (G : SimpleGraph (R × Fin (2 * d))) (b : R → B) (F t : ℝ) (β : B)
    (ν : ({r // b r = β} → Fin (2 * d)) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ν x
  sum_eq : ∑ x, ν x = 1
  marginal : ∀ r v, ∑ x, (if x r = v then ν x else 0) = 1 / (2 * d)
  density : ∀ x, (2 * d) ^ Fintype.card {r // b r = β} * ν x ≤ F
  conflict : ∀ x, ν x ≠ 0 → ∀ r s : {r // b r = β}, r ≠ s →
    G.Adj (r, x r) (s, x s) → Light G t r s

open scoped Classical in
/-- **Blocks with weak links between them** (a statement). For all `k`, `F` and `ε > 0` there is
`δ > 0` such that the following holds. Let every label have at most `d` neighbours in the other
rows, let every block have at most `k` rows, and let the links between different blocks be light for
`δ d`. For each block let `ν β` be a law as above. Then the logarithm of the number of
independent transversals is at least the sum of the entropies of these laws, minus `1 - log 2` times
the sum over the rows of the average of `outside / d`, minus `ε` for each row. -/
def WeakBound : Prop :=
  ∀ (k : ℕ) (F ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (R B : Type) [Fintype R] [Fintype B] (d : ℕ) (G : SimpleGraph (R × Fin (2 * d))) (b : R → B)
      (ν : ∀ β, ({r // b r = β} → Fin (2 * d)) → ℝ), 0 < d → (∀ v, degree G v ≤ d) →
      (∀ β, Fintype.card {r // b r = β} ≤ k) → (∀ r s, b r ≠ b s → Light G (δ * d) r s) →
      (∀ β, IsBlockLaw G b F (δ * d) β (ν β)) →
      exp (∑ β, ∑ x, negMulLog (ν β x)
        - (1 - log 2) * ∑ r, ∑ v, 1 / (2 * d) * (outside G b (r, v) / d : ℝ)
        - ε * Fintype.card R) ≤ count G

theorem Light.symm {G : SimpleGraph (R × Fin (2 * d))} {t : ℝ} {r s : R} (h : Light G t r s) :
    Light G t s r := ⟨h.2, h.1⟩

theorem Light.mono {G : SimpleGraph (R × Fin (2 * d))} {t t' : ℝ} {r s : R} (h : Light G t r s)
    (ht : t ≤ t') : Light G t' r s := ⟨fun v ↦ (h.1 v).trans ht, fun w ↦ (h.2 w).trans ht⟩

/-- The links that are not light. -/
def heavy (G : SimpleGraph (R × Fin (2 * d))) (t : ℝ) : SimpleGraph R where
  Adj r s := r ≠ s ∧ ¬ Light G t r s
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hl ↦ h.2 hl.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The dense links: every label of `r` has at least `a` neighbours in `s`, every label of `s` has
at least `b` neighbours in `r`, and `a + b ≥ d`. -/
def dense (G : SimpleGraph (R × Fin (2 * d))) : SimpleGraph R where
  Adj r s := r ≠ s ∧ ∃ a b, d ≤ a + b ∧ (∀ v, a ≤ linkDegree G (r, v) s) ∧
    ∀ w, b ≤ linkDegree G (s, w) r
  symm := ⟨fun _ _ ⟨h, a, b, hab, ha, hb⟩ ↦ ⟨h.symm, b, a, by rwa [add_comm], hb, ha⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem dense_le_heavy {G : SimpleGraph (R × Fin (2 * d))} (hd : 0 < d) {δ : ℝ} (hδ : δ < 1 / 2) :
    dense G ≤ heavy G (δ * d) := by
  rintro r s ⟨hne, a, b, hab, ha, hb⟩
  refine ⟨hne, fun hl ↦ ?_⟩
  have v : Fin (2 * d) := ⟨0, by lia⟩
  have h1 : (a : ℝ) ≤ δ * d := (Nat.cast_le.mpr (ha v)).trans (hl.1 v)
  have h2 : (b : ℝ) ≤ δ * d := (Nat.cast_le.mpr (hb v)).trans (hl.2 v)
  have h3 : (d : ℝ) ≤ a + b := by exact_mod_cast hab
  have h4 : (0 : ℝ) < d := by exact_mod_cast hd
  nlinarith

end WeakLinks

module

public import FiveQuarters
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

/-!
# Graphs of maximum degree two with 5 / 4 of the least number of independent transversals

There are `n` rows with four labels each, and the label `a` of the row `i` is the pair `(i, a)`. A
graph of maximum degree at most `2` on these labels has at least `2 ^ (n + 1)` independent
transversals. The statement uses Mathlib only.
-/

@[expose] public section

namespace CheckFiveQuarters

open Finset
open scoped Classical

/-- For every `n ≥ 3` there is a graph of maximum degree at most `2` with exactly
`5 / 4 * 2 ^ (n + 1)` independent transversals. -/
theorem exists_five_quarters (n : ℕ) (hn : 3 ≤ n) : ∃ G : SimpleGraph (Fin n × Fin 4),
    (∀ p, #{q | G.Adj p q} ≤ 2) ∧
      (#{x : Fin n → Fin 4 | ∀ i j, i ≠ j → ¬ G.Adj (i, x i) (j, x j)} : ℚ) =
        5 / 4 * 2 ^ (n + 1) := by
  obtain ⟨G, h1, h2⟩ := FiveQuarters.exists_graph hn
  refine ⟨G, h1, ?_⟩
  have h3 (x : Fin n → Fin 4) : (∀ i j, i ≠ j → ¬ G.Adj (i, x i) (j, x j)) ↔
      ∀ i j, ¬ G.Adj (i, x i) (j, x j) :=
    ⟨fun h i j hA ↦ h i j (fun hij ↦ hA.ne (by rw [hij])) hA, fun h i j _ ↦ h i j⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  simp only [h3, h2]
  push_cast [Nat.add_sub_cancel]
  ring

end CheckFiveQuarters

#print axioms CheckFiveQuarters.exists_five_quarters

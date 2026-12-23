module

public import ClearSets.FourRows.Slopes

/-!
# The test of the slopes in two parts

For many rows the test `slopesValid` is split: `firstValid` for the first lists of slopes, and
`restValid` for the others.
-/

@[expose] public section

namespace ClearSets.FourRows

/-- The slopes for `k`, `k + 1`, … rows with conflicts, one number for each list. -/
def someRowsValid (n : Nat) (c q : Int) (base : List Int) (stars : List (List Int)) :
    Nat → List (List Int) → Bool
  | _, [] => true
  | k, l :: L =>
      rowValid n c q base stars k ((k + 1) / 2) l && someRowsValid n c q base stars (k + 1) L

/-- The first part of the test. -/
def firstValid (n : Nat) (c q : Int) (base : List Int) (stars : List (List Int))
    (slopes : List (List Int)) : Bool :=
  force c fun c ↦ forceList base fun base ↦ forceLists stars fun stars ↦
    someRowsValid n c q base stars 1 slopes

/-- The second part of the test, from `k` rows with conflicts on. -/
def restValid (n : Nat) (c q : Int) (base : List Int) (stars : List (List Int)) (k : Nat)
    (slopes : List (List Int)) : Bool :=
  force c fun c ↦ forceList base fun base ↦ forceLists stars fun stars ↦
    (nonneg (q - 1) && nonneg (c * (quadruples n : Nat) - intHorner 0 base)) &&
      rowsValid n c q base stars k slopes

lemma rowsValid_append {n : ℕ} {c q : ℤ} {base : List ℤ} {stars : List (List ℤ)} {k : ℕ}
    {L L' : List (List ℤ)} (h : someRowsValid n c q base stars k L = true)
    (h' : rowsValid n c q base stars (k + L.length) L' = true) :
    rowsValid n c q base stars k (L ++ L') = true := by
  induction L generalizing k with
  | nil => exact h'
  | cons l L ih =>
    rw [someRowsValid, Bool.and_eq_true] at h
    rw [List.cons_append, rowsValid, Bool.and_eq_true]
    refine ⟨h.1, ih h.2 ?_⟩
    rwa [Nat.add_assoc, Nat.add_comm 1]

/-- Both parts together. -/
theorem slopesValid_append {n : ℕ} {c q : ℤ} {base : List ℤ} {stars : List (List ℤ)}
    {L L' : List (List ℤ)} (h : firstValid n c q base stars L = true)
    (h' : restValid n c q base stars (1 + L.length) L' = true) :
    slopesValid n c q base stars (L ++ L') = true := by
  simp only [firstValid, restValid, slopesValid, force_eq, forceList_eq, forceLists_eq,
    Bool.and_eq_true] at h h' ⊢
  exact ⟨h'.1, rowsValid_append h h'.2⟩

end ClearSets.FourRows

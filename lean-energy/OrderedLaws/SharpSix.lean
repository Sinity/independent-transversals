import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Two uniform rows of four labels. Label 3 is the star on each side.
K i j is a conditional probability given first label i. Column sums
equal to one express uniformity of the second row.
-/
namespace SharpSix

abbrev Label := Fin 4

def six (i j : Label) : Bool := i != 3 && j != 3 && i != j
def five (i j : Label) : Bool := six i j && !(i == 0 && j == 1)

def degree (e : Label → Label → Bool) (i : Label) : ℕ :=
  (if e i 0 then 1 else 0) + (if e i 1 then 1 else 0) +
  (if e i 2 then 1 else 0) + (if e i 3 then 1 else 0)

/-- Both degrees are at most two. The last column is empty, hence
deleting a least loaded column leaves exactly n incidences. -/
def Shape (e : Label → Label → Bool) (n : ℕ) : Prop :=
  (∀ i, degree e i ≤ 2) ∧ (∀ j, degree (flip e) j ≤ 2) ∧
  degree (flip e) 3 = 0 ∧
  degree e 0 + degree e 1 + degree e 2 + degree e 3 = n

theorem shapes : Shape six 6 ∧ Shape five 5 := by
  unfold Shape
  decide

def total (p : Label → ℝ) := p 0 + p 1 + p 2 + p 3

def Kernel (e : Label → Label → Bool) (K : Label → Label → ℝ) : Prop :=
  (∀ i j, 0 ≤ K i j) ∧ (∀ i j, e i j = true → K i j = 0) ∧
  (∀ i, total (K i) = 1) ∧ (∀ j, total (flip K j) = 1)

def Cap (p : Label → ℝ) : Prop := ∀ j, p j ≤ 1 / 2

def Energy (p : Label → ℝ) : Prop := 4 * total (fun j => p j ^ 2) ≤ 2

/-- On a two-point support either cap forces at least half on the star. -/
private theorem half (x y : ℝ) (s : x + y = 1)
    (h : x ≤ 1 / 2 ∨ 4 * (x ^ 2 + y ^ 2) ≤ 2) : 1 / 2 ≤ y := by
  rcases h with h | h
  · linarith
  · have eq : (x - y) ^ 2 = 0 := by
      nlinarith [congrArg (fun z : ℝ => z ^ 2) s, sq_nonneg (x - y)]
    have := sq_eq_zero_iff.mp eq
    linarith

/-- Even allowing the choice of cap to vary by history is impossible. -/
theorem obstruction (K : Label → Label → ℝ) (hk : Kernel six K)
    (hc : ∀ i, Cap (K i) ∨ Energy (K i)) : False := by
  obtain ⟨pos, legal, rows, cols⟩ := hk
  have b0 : 1 / 2 ≤ K 0 3 := by
    apply half (K 0 0) (K 0 3)
    · simpa [total, legal 0 1 (by decide), legal 0 2 (by decide)] using rows 0
    · simpa [Energy, total, legal 0 1 (by decide), legal 0 2 (by decide)] using
        (hc 0).imp (fun h => h 0) id
  have b1 : 1 / 2 ≤ K 1 3 := by
    apply half (K 1 1) (K 1 3)
    · simpa [total, legal 1 0 (by decide), legal 1 2 (by decide)] using rows 1
    · simpa [Energy, total, legal 1 0 (by decide), legal 1 2 (by decide)] using
        (hc 1).imp (fun h => h 1) id
  have b2 : 1 / 2 ≤ K 2 3 := by
    apply half (K 2 2) (K 2 3)
    · simpa [total, legal 2 0 (by decide), legal 2 1 (by decide)] using rows 2
    · simpa [Energy, total, legal 2 0 (by decide), legal 2 1 (by decide)] using
        (hc 2).imp (fun h => h 2) id
  have col := cols 3
  simp only [total, flip] at col
  linarith [b0, b1, b2, pos 3 3]

/-- Delete just conflict (0,1). Each row lists two equally likely choices. -/
noncomputable def exampleK (i j : Label) : ℝ :=
  if (i.val, j.val) ∈ ([(0,0), (0,1), (1,1), (1,3), (2,2), (2,3), (3,0), (3,2)] :
      List (ℕ × ℕ)) then 1 / 2 else 0

private theorem cases4 : ∀ i : Label, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem feasible : Kernel five exampleK ∧ ∀ i, Cap (exampleK i) ∧ Energy (exampleK i) := by
  unfold Kernel Cap Energy
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    unfold exampleK
    split <;> norm_num
  · intro i j
    rcases cases4 i with rfl | rfl | rfl | rfl <;>
      rcases cases4 j with rfl | rfl | rfl | rfl <;>
      intro h <;> first | rfl | exact absurd h (by decide)
  · intro i
    rcases cases4 i with rfl | rfl | rfl | rfl
    · change (1 / 2 : ℝ) + (1 / 2 : ℝ) + (0 : ℝ) + (0 : ℝ) = 1
      norm_num
    · change (0 : ℝ) + (1 / 2 : ℝ) + (0 : ℝ) + (1 / 2 : ℝ) = 1
      norm_num
    · change (0 : ℝ) + (0 : ℝ) + (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1
      norm_num
    · change (1 / 2 : ℝ) + (0 : ℝ) + (1 / 2 : ℝ) + (0 : ℝ) = 1
      norm_num
  · intro j
    rcases cases4 j with rfl | rfl | rfl | rfl
    · change (1 / 2 : ℝ) + (0 : ℝ) + (0 : ℝ) + (1 / 2 : ℝ) = 1
      norm_num
    · change (1 / 2 : ℝ) + (1 / 2 : ℝ) + (0 : ℝ) + (0 : ℝ) = 1
      norm_num
    · change (0 : ℝ) + (0 : ℝ) + (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1
      norm_num
    · change (0 : ℝ) + (1 / 2 : ℝ) + (1 / 2 : ℝ) + (0 : ℝ) = 1
      norm_num
  · intro i
    constructor
    · intro j
      unfold exampleK
      split <;> norm_num
    · rcases cases4 i with rfl | rfl | rfl | rfl
      · change 4 * ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) ≤ 2
        norm_num
      · change 4 * ((0 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) ≤ 2
        norm_num
      · change 4 * ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) ≤ 2
        norm_num
      · change 4 * ((1 / 2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 + (0 : ℝ) ^ 2) ≤ 2
        norm_num

#print axioms shapes
#print axioms obstruction
#print axioms feasible
end SharpSix

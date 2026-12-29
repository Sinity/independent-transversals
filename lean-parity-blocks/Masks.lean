import Std

namespace Counts28

/- h is the signed difference of exact conflict histograms.
   An active mask bit forces the corresponding conflict bit to false.
   An inactive mask bit sums both branches. -/
def avoid (h : List Bool → Int) : List Bool → Int
  | [] => h []
  | true :: m => avoid (fun w => h (false :: w)) m
  | false :: m => avoid (fun w => h (false :: w)) m +
                  avoid (fun w => h (true :: w)) m

theorem allActive (n : Nat) (h : List Bool → Int) :
    avoid h (List.replicate n true) = h (List.replicate n false) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, avoid, ih]

/-- The opposite corner can be
    reached by continuing the same strict-mask argument on the tail. -/
theorem signedCorner (n : Nat) (h : List Bool → Int)
    (zero : ∀ m : List Bool, m.length = n → false ∈ m → avoid h m = 0) :
    h (List.replicate n false) = (-1 : Int)^n * h (List.replicate n true) := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    have tail : ∀ m : List Bool, m.length = n → false ∈ m →
        avoid (fun w => h (true :: w)) m = 0 := by
      intro m len mem
      have a := zero (true :: m) (by simp [len]) (by simp [mem])
      have b := zero (false :: m) (by simp [len]) (by simp)
      simp only [avoid] at a b
      omega
    have link := zero (false :: List.replicate n true) (by simp) (by simp)
    rw [avoid, allActive, allActive] at link
    have step := ih (fun w => h (true :: w)) tail
    rw [List.replicate_succ, List.replicate_succ, Int.pow_succ', Int.mul_assoc,
        Int.neg_one_mul]
    omega

theorem lastGap (n : Nat) (h : List Bool → Int)
    (zero : ∀ m : List Bool, m.length = n → false ∈ m → avoid h m = 0) :
    avoid h (List.replicate n true) = (-1 : Int)^n * h (List.replicate n true) := by
  rw [allActive, signedCorner n h zero]

#print axioms allActive
#print axioms signedCorner
#print axioms lastGap
end Counts28

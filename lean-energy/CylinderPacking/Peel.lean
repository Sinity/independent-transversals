import Std

namespace Peel

/-- Mixed-cylinder costs on the two slices, and singleton indicators. -/
structure Pair where
  clean : Nat
  other : Nat
  left : Bool
  right : Bool

def charge (B old : Nat) (p : Pair) : Nat :=
  old + p.clean + p.other + (if p.left then B else 0) + (if p.right then B else 0)

/-- If no singleton covers a slice, restriction (plus excluded neighbours
for the second slice) gives an old cover. -/
def Valid (T B old : Nat) (p : Pair) : Prop :=
  (p.left = false → T ≤ old + p.clean) ∧
  (p.right = false → T ≤ old + p.other + B)

theorem lower {T B old : Nat} (cap : T ≤ 2*B) (ps : List Pair)
    (ok : ∀ p ∈ ps, Valid T B old p) :
    ps.length * T ≤ (ps.map (charge B old)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have step : T ≤ charge B old p := by
      obtain ⟨hl, hr⟩ := ok p (by simp)
      unfold charge
      cases a : p.left <;> cases b : p.right <;> simp [a, b] at hl hr ⊢ <;> omega
    have tail := ih (fun q h => ok q (List.mem_cons_of_mem _ h))
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
    omega

/-- The arithmetic consequence for a chain of four-label extensions.
The input witnesses for the slice inequalities come from the written
restriction argument. No graph enumeration is formalized here. -/
theorem amplify (C : Nat → Nat) (base : C 0 = 32)
    (upper : ∀ n, C n ≤ 32 * 2^n)
    (slices : ∀ n, ∃ old ps, List.length ps = 2 ∧
      (∀ p ∈ ps, Valid (C n) (16 * 2^n) old p) ∧
      (ps.map (charge (16 * 2^n) old)).sum = C (n+1)) (h : Nat) :
    C h = 31 * 2^h + 2^h := by
  induction h with
  | zero => simpa using base
  | succ n ih =>
    obtain ⟨old, ps, len, ok, cost⟩ := slices n
    have cap : C n ≤ 2 * (16 * 2^n) := by have := upper n; omega
    have lo := lower cap ps ok
    rw [len, cost] at lo
    have hi := upper (n+1)
    rw [Nat.pow_succ] at hi ⊢
    omega

#print axioms lower
#print axioms amplify
end Peel

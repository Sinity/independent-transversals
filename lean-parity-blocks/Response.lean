import Fiber
import Core
import Masks
namespace Fiber29
open Counts28

def weight : List (Int × Int) → Pay
  | [], _ => 1
  | _ :: _, [] => 0
  | (x,y) :: ps, b :: w => (if b then y else x) * weight ps w

theorem scale (m : Nat) (c : Bool) (x : Int) (f : Pay) :
    words m c (fun w => x * f w) = x * words m c f := by
  induction m generalizing c f with
  | zero => cases c <;> simp [words]
  | succ m ih => simp only [words, ih, Int.mul_add]

theorem evaluate (ps : List (Int × Int)) (c : Bool) :
    words ps.length c (weight ps) = mass ps c := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    simp [words, weight, scale, ih, mass]

theorem partition (g : Net n m k) (q : Bits n) (ps : List (Int × Int))
    (h : ps.length = m) : count g q (weight ps) = 2^k * mass ps (total q) := by
  rw [elimination, ← h, evaluate]

theorem signal (g : Net n m k) (q r : Bits n) (hq : total q = false)
    (hr : total r = true) (ps : List (Int × Int)) (h : ps.length = m) :
    count g q (weight ps) - count g r (weight ps) =
      2^k * (ps.map fun p => p.1 - p.2).prod := by
  rw [partition g q ps h, partition g r ps h, hq, hr, ← Int.mul_sub, gap]

def response (g : Net n m k) (q : Bits n) (mask : List Bool) (x : Int) :=
  count g q (weight (tests mask x))

theorem strict (g : Net n m k) (q r : Bits n) (mask : List Bool) (x : Int)
    (h : mask.length = m) (off : false ∈ mask) :
    response g q mask x = response g r mask x := by
  have e : (tests mask x).length = m := by simp [tests, h]
  unfold response
  rw [partition g q _ e, partition g r _ e]
  cases total q <;> cases total r <;> simp [strictMask mask x off]

theorem full (g : Net n m k) (q r : Bits n) (hq : total q = false)
    (hr : total r = true) (x : Int) :
    response g q (List.replicate m true) x - response g r (List.replicate m true) x =
      2^k * (-x)^m := by
  have e : (tests (List.replicate m true) x).length = m := by simp [tests]
  unfold response
  rw [partition g q _ e, partition g r _ e, hq, hr, ← Int.mul_sub, fullMask]

/-- Conflict bits are complements of the disagreement bits. -/
def hist (g : Net n m k) (q : Bits n) (b : List Bool) :=
  count g q (fun z => if z = b.map Bool.not then 1 else 0)

theorem avoidParity (mask : List Bool) (c : Bool) (a : Int) :
    avoid (fun b => if parity (b.map Bool.not) = c then a else 0) mask =
      a * mass (tests mask 1) c := by
  induction mask generalizing c with
  | nil => cases c <;> simp [avoid, parity, tests, mass]
  | cons b mask ih =>
    cases b <;> simp [avoid, parity, tests, mass, Bool.not_eq_eq_eq_not, ih, Int.mul_add]
    omega

theorem localAvoid (mask : List Bool) (h j : Pay)
    (e : ∀ b, b.length = mask.length → h b = j b) : avoid h mask = avoid j mask := by
  induction mask generalizing h j with
  | nil => exact e [] rfl
  | cons b mask ih =>
    cases b <;> simp only [avoid]
    · congr 1 <;> apply ih <;> intro w hw <;> apply e <;> simp [hw]
    all_goals apply ih; intro w hw; apply e; simp [hw]

theorem histogram (g : Net n m k) (q : Bits n) (mask : List Bool)
    (h : mask.length = m) : avoid (hist g q) mask = response g q mask 1 := by
  unfold response
  rw [partition g q _ (by simp [tests, h]), ← avoidParity]
  apply localAvoid
  intro b hb
  unfold hist
  rw [fibre g q _ (by simp [hb,h]), show m+1-n = k by have := sizes g; omega]

#print axioms signal
#print axioms strict
#print axioms full
#print axioms histogram
end Fiber29

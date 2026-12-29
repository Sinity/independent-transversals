import Std
namespace Fiber29

abbrev Bits (n : Nat) := Fin n → Bool

def total : {n : Nat} → Bits n → Bool
  | 0, _ => false
  | _+1, q => q 0 ^^ total (fun i => q i.succ)

def put (q : Bits n) (v : Fin n) (a : Bool) : Bits n :=
  fun i => if i = v then q i ^^ a else q i

theorem total_put (q : Bits n) (v : Fin n) (a : Bool) :
    total (put q v a) = (total q ^^ a) := by
  induction n with
  | zero => exact Fin.elim0 v
  | succ n ih =>
    simp only [total]
    cases v using Fin.cases with
    | zero =>
      simp only [put, Fin.succ_ne_zero, ite_false, ite_true]
      rw [Bool.xor_assoc, Bool.xor_comm a, ← Bool.xor_assoc]
    | succ v =>
      have e : (fun i : Fin n => put q v.succ a i.succ) =
          put (fun i => q i.succ) v a := by funext i; simp [put]
      rw [e, ih, Bool.xor_assoc]
      simp [put, Ne.symm (Fin.succ_ne_zero v)]

/-- Row 0 is the new leaf. Old vertices shift by one. The final index
counts chords. Chords can occur at any stage, including above all leaves. -/
inductive Net : Nat → Nat → Nat → Type where
  | root : Net 1 0 0
  | leaf : Net n m k → Fin n → Net (n+1) (m+1) k
  | chord : Net n m k → Fin n → Fin n → Net n (m+1) (k+1)

theorem sizes (g : Net n m k) : m + 1 = n + k ∧ 0 < n := by
  induction g <;> omega

abbrev Pay := List Bool → Int

/-- Sum over the four endpoint choices per edge. A vertex may be
discarded only when its residual equation holds. -/
def count : {n m k : Nat} → Net n m k → Bits n → Pay → Int
  | _, _, _, .root, q, f => if q 0 then 0 else f []
  | _, _, _, .leaf g v, q, f =>
    let term := fun a b : Bool =>
      if q 0 = a then count g (put (fun i => q i.succ) v b)
        (fun w => f ((a ^^ b) :: w)) else 0
    term false false + term false true + term true false + term true true
  | _, _, _, .chord g u v, q, f =>
    let term := fun a b : Bool => count g (put (put q u a) v b)
      (fun w => f ((a ^^ b) :: w))
    term false false + term false true + term true false + term true true

def words : Nat → Bool → Pay → Int
  | 0, c, f => if c then 0 else f []
  | m+1, c, f => words m c (fun w => f (false :: w)) +
      words m (!c) (fun w => f (true :: w))

theorem elimination (g : Net n m k) (q : Bits n) (f : Pay) :
    count g q f = 2^k * words m (total q) f := by
  induction g generalizing f with
  | root => simp [count, total, words]
  | @leaf n m k g v ih =>
    simp only [count, ih, total_put, words, total, Int.mul_add]
    cases q 0 <;> simp <;> omega
  | @chord n m k g u v ih =>
    simp only [count, ih, total_put, words, Int.pow_succ', Int.mul_add, Int.mul_assoc]
    simp <;> omega

def parity : List Bool → Bool
  | [] => false
  | a :: w => a ^^ parity w

theorem single (w : List Bool) (c : Bool) :
    words w.length c (fun z => if z = w then 1 else 0) =
      if parity w = c then 1 else 0 := by
  have zero (m : Nat) (b : Bool) : words m b (fun _ => 0) = 0 := by
    induction m generalizing b with
    | zero => simp [words]
    | succ m ih => simp [words, ih]
  induction w generalizing c with
  | nil => cases c <;> rfl
  | cons a w ih =>
    cases a <;> simp [words, parity, zero, ih]

theorem fibre (g : Net n m k) (q : Bits n) (w : List Bool) (hw : w.length = m) :
    count g q (fun z => if z = w then 1 else 0) =
      if parity w = total q then 2^(m+1-n) else 0 := by
  have e : m+1-n = k := by have := sizes g; omega
  rw [elimination, e, ← hw, single]
  split <;> simp

#print axioms elimination
#print axioms fibre
end Fiber29

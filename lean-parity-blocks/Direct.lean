import Colour
namespace Fiber29

def Pairs : Nat → Type
  | 0 => Unit
  | m+1 => (Bool × Bool) × Pairs m

def allPairs : (m : Nat) → (Pairs m → Int) → Int
  | 0, f => f ()
  | m+1, f =>
    let t := fun a b => allPairs m (fun w => f ((a,b), w))
    t false false + t false true + t true false + t true true

def disagreements : (m : Nat) → Pairs m → List Bool
  | 0, _ => []
  | m+1, ((a,b), w) => (a ^^ b) :: disagreements m w

/-- Forward computation, accumulating both endpoint bits into their rows. -/
def boundary : {n m k : Nat} → Net n m k → Pairs m → Bits n
  | _, _, _, .root, _ => fun _ => false
  | _, _, _, .leaf g v, ((a,b), w) => Fin.cases a (put (boundary g w) v b)
  | _, _, _, .chord g u v, ((a,b), w) => put (put (boundary g w) v b) u a

open Classical in
noncomputable def direct (g : Net n m k) (q : Bits n) (f : Pay) : Int :=
  allPairs m (fun z => if boundary g z = q then f (disagreements m z) else 0)

theorem swap (s t : Bits n) (v : Fin n) (b : Bool) :
    put s v b = t ↔ s = put t v b := by
  have inv (p : Bits n) : put (put p v b) v b = p := by
    funext i
    by_cases h : i = v <;> cases b <;> simp [put, h]
  constructor
  · intro h; rw [← h, inv]
  · intro h; rw [h, inv]

theorem splitRow (s : Bits n) (q : Bits (n+1)) (a : Bool) :
    (Fin.cases a s : Bits (n+1)) = q ↔ q 0 = a ∧ s = fun i => q i.succ := by
  constructor
  · intro h; rw [← h]; simp
  · rintro ⟨h, rfl⟩
    funext i
    cases i using Fin.cases <;> simp [h]

theorem zeroPairs (m : Nat) : allPairs m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [allPairs, ih, Int.add_zero]

theorem direct_eq (g : Net n m k) (q : Bits n) (f : Pay) :
    direct g q f = count g q f := by
  classical
  induction g generalizing f with
  | root =>
    have e : (fun _ : Fin 1 => false) = q ↔ q 0 = false := by
      constructor
      · intro h; rw [← h]
      · intro h; funext i; rw [show i = 0 by omega, h]
    simp only [direct, allPairs, boundary, disagreements, e, count]
    cases q 0 <;> rfl
  | leaf g v ih =>
    simp only [count, ← ih, direct, allPairs, boundary, disagreements, splitRow, swap]
    cases q 0 <;> simp [zeroPairs]
  | chord g u v ih =>
    simp only [count, ← ih, direct, allPairs, boundary, disagreements, swap]

theorem directFibre (g : Net n m k) (q : Bits n) (w : List Bool) (hw : w.length = m) :
    direct g q (fun z => if z = w then 1 else 0) =
      if parity w = total q then 2^(m+1-n) else 0 := by
  rw [direct_eq, fibre g q w hw]

noncomputable def allRows (g : Net n m k) (c : Nat) (q : Bits n) (s : List Bool) (x : Int) :=
  over g (fun p : Paint n c =>
    direct g q (weight (Counts28.tests (restrictMask s (same g p)) x)))

theorem directGap (g : Net n m k) (c : Nat) (q r : Bits n)
    (hq : total q = false) (hr : total r = true)
    (s : List Bool) (h : s.length = m) (x : Int) :
    allRows g c q s x - allRows g c r s x =
      if false ∈ s then 0 else c * (2^k * (-x)^m) := by
  simp only [allRows, direct_eq]
  exact colouredGap g c q r hq hr s h x

#print axioms direct_eq
#print axioms directFibre
#print axioms directGap

open Counts28

theorem both (ps : List (Int × Int)) :
    mass ps false + mass ps true = (ps.map fun p => p.1 + p.2).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    simp only [mass, Bool.not_false, Bool.not_true, List.map_cons, List.prod_cons]
    rw [← ih, Int.add_mul, Int.mul_add, Int.mul_add]
    omega

def specify : Option Bool → Int × Int
  | none => (1,1)
  | some false => (1,0)
  | some true => (0,1)

theorem choices (s : List (Option Bool)) :
    ((s.map specify).map fun p => p.1 + p.2).prod = 2^(s.count none) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ih, List.count_cons]
    cases a with
    | none => simp [specify, Int.pow_succ']
    | some a => cases a <;> simp [specify]

/-- Every specified bit is a disagreement bit, none is unobserved. -/
theorem projection (g : Net n m k) (q : Bits n) (s : List (Option Bool))
    (h : s.length = m) (off : none ∈ s) :
    direct g q (weight (s.map specify)) = 2^(k + (s.count none - 1)) := by
  rw [direct_eq, partition g _ _ (by simp [h]), Int.pow_add]
  have eq := invisible (s.map specify) 1 (List.mem_map.mpr ⟨none,off,rfl⟩)
  have e := both (s.map specify)
  have pos : 0 < s.count none := List.count_pos_iff.mpr off
  have pow : (2:Int)^(s.count none) = 2^(s.count none - 1) * 2 := by
    rw [← Int.pow_succ, show (s.count none - 1).succ = s.count none by omega]
  rw [choices, pow] at e
  apply congrArg (fun z : Int => 2^k * z)
  cases total q <;> omega

#print axioms projection
end Fiber29

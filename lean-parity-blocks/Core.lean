import Std

/- A bit is true for disagreement. false charge means even parity.
   Each pair gives weights for agreement and disagreement respectively. -/
namespace Counts28

def mass : List (Int × Int) → Bool → Int
  | [], b => if b then 0 else 1
  | (x,y) :: ws, b => x * mass ws b + y * mass ws (!b)

theorem gap (ws : List (Int × Int)) :
    mass ws false - mass ws true = (ws.map fun p => p.1 - p.2).prod := by
  induction ws with
  | nil => decide
  | cons p ws ih =>
    obtain ⟨x,y⟩ := p
    simp only [mass, Bool.not_false, Bool.not_true, List.map_cons, List.prod_cons]
    rw [← ih, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega

theorem invisible (ws : List (Int × Int)) (a : Int) (h : (a,a) ∈ ws) :
    mass ws false = mass ws true := by
  induction ws with
  | nil => simp at h
  | cons p ws ih =>
    rcases List.mem_cons.mp h with e | e
    · subst p
      simp only [mass, Bool.not_false, Bool.not_true]
      omega
    · simp only [mass, Bool.not_false, Bool.not_true, ih e]

def tests (mask : List Bool) (x : Int) : List (Int × Int) :=
  mask.map fun on => if on then (1-x,1) else (1,1)

theorem strictMask (mask : List Bool) (x : Int) (h : false ∈ mask) :
    mass (tests mask x) false = mass (tests mask x) true := by
  apply invisible _ 1
  exact List.mem_map.mpr ⟨false,h,rfl⟩

theorem fullMask (n : Nat) (x : Int) :
    mass (tests (List.replicate n true) x) false -
    mass (tests (List.replicate n true) x) true = (-x)^n := by
  rw [gap]
  induction n with
  | zero => simp [tests]
  | succ n ih =>
    rw [List.replicate_succ, Int.pow_succ']
    change ((1-x : Int) - 1) * _ = _
    rw [show (1-x : Int) - 1 = -x by omega]
    exact congrArg (fun z : Int => -x * z) ih

#print axioms gap
#print axioms invisible
#print axioms strictMask
#print axioms fullMask
end Counts28

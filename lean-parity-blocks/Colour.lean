import Response
namespace Fiber29

abbrev Paint (n c : Nat) := Fin n → Fin c

def sumFin : {c : Nat} → (Fin c → Int) → Int
  | 0, _ => 0
  | _+1, f => f 0 + sumFin (fun i => f i.succ)

theorem constSum (a : Int) : sumFin (fun _ : Fin c => a) = c * a := by
  induction c with
  | zero => simp [sumFin]
  | succ c ih => rw [sumFin, ih, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

theorem delta (v : Fin c) (a : Int) :
    sumFin (fun i => if i = v then a else 0) = a := by
  induction c with
  | zero => exact Fin.elim0 v
  | succ c ih =>
    cases v using Fin.cases with
    | zero => simp [sumFin, Fin.succ_ne_zero, constSum]
    | succ v => simp [sumFin, Ne.symm (Fin.succ_ne_zero v), ih]

theorem subFin (f h : Fin c → Int) :
    sumFin f - sumFin h = sumFin (fun i => f i - h i) := by
  induction c with
  | zero => simp [sumFin]
  | succ c ih =>
    simp only [sumFin]
    rw [← ih]
    omega

def over : {n m k : Nat} → Net n m k → (Paint n c → Int) → Int
  | _, _, _, .root, f => sumFin (fun a => f (fun _ => a))
  | _, _, _, .leaf g _, f => over g (fun p => sumFin (fun a => f (Fin.cases a p)))
  | _, _, _, .chord g _ _, f => over g f

theorem overSub (g : Net n m k) (f h : Paint n c → Int) :
    over g f - over g h = over g (fun p => f p - h p) := by
  induction g with
  | root => simp only [over, subFin]
  | leaf g v ih => simp only [over, ih, subFin]
  | chord g u v ih => exact ih f h

def same : {n m k : Nat} → Net n m k → Paint n c → List Bool
  | _, _, _, .root, _ => []
  | _, _, _, .leaf g v, p => decide (p 0 = p v.succ) :: same g (fun i => p i.succ)
  | _, _, _, .chord g u v, p => decide (p u = p v) :: same g p

@[simp] theorem sameLength (g : Net n m k) (p : Paint n c) : (same g p).length = m := by
  induction g <;> simp_all [same]

theorem constantPaint (g : Net n m k) (p : Paint n c) (h : false ∉ same g p) :
    ∀ i j, p i = p j := by
  induction g with
  | root =>
    intro i j
    rw [show i = j by omega]
  | leaf g v ih =>
    simp [same] at h
    have e : ∀ i, p i = p v.succ := by
      intro i
      cases i using Fin.cases with
      | zero => exact h.1
      | succ i => exact ih _ h.2 i v
    exact fun i j => (e i).trans (e j).symm
  | chord g u v ih => exact ih p (fun e => h (List.mem_cons_of_mem _ e))

theorem mono (g : Net n m k) (c : Nat) (a : Int) :
    over g (fun p : Paint n c => if false ∈ same g p then 0 else a) = c * a := by
  induction g with
  | root => simp [over, same, constSum]
  | leaf g v ih =>
    rw [over, ← ih]
    apply congrArg (over g)
    funext p
    by_cases h : false ∈ same g p
    · simp [same, h, constSum]
    · simp [same, h]
      refine Eq.trans ?_ (delta (p v) a)
      apply congrArg sumFin
      funext i
      by_cases e : i = p v <;> simp [e]
  | chord g u v ih =>
    rw [over, ← ih]
    apply congrArg (over g)
    funext p
    by_cases h : false ∈ same g p
    · simp [same, h]
    · simp [same, h, constantPaint g p h u v]

def restrictMask (s t : List Bool) := s.zipWith (· && ·) t

theorem off (s t : List Bool) (e : s.length = t.length)
    (h : false ∈ s ∨ false ∈ t) : false ∈ restrictMask s t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all
  | cons a s ih =>
    cases t with
    | nil => simp at e
    | cons b t =>
      cases a <;> cases b <;> simp_all [restrictMask]

def coloured (g : Net n m k) (c : Nat) (q : Bits n) (mask : List Bool) (x : Int) :=
  over g (fun p : Paint n c => response g q (restrictMask mask (same g p)) x)

theorem colouredGap (g : Net n m k) (c : Nat) (q r : Bits n)
    (hq : total q = false) (hr : total r = true)
    (mask : List Bool) (h : mask.length = m) (x : Int) :
    coloured g c q mask x - coloured g c r mask x =
      if false ∈ mask then 0 else c * (2^k * (-x)^m) := by
  have rep (s : List Bool) (hs : false ∉ s) : s = List.replicate s.length true := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      simp at hs
      rw [List.length_cons, List.replicate_succ, ih hs.2] <;> simp [hs.1]
  unfold coloured
  rw [overSub]
  suffices e : ∀ p : Paint n c,
      response g q (restrictMask mask (same g p)) x -
      response g r (restrictMask mask (same g p)) x =
      if false ∈ same g p then 0 else if false ∈ mask then 0 else 2^k * (-x)^m by
    simp only [e, mono]
    split <;> simp
  intro p
  have len : (restrictMask mask (same g p)).length = m := by simp [restrictMask,h]
  by_cases z : false ∈ mask ∨ false ∈ same g p
  · rw [strict g q r _ x len (off _ _ (by simp [h]) z)]
    rcases z with z|z <;> simp [z]
  · simp only [not_or] at z
    rw [ite_eq_right z.2, ite_eq_right z.1, rep mask z.1, rep _ z.2, sameLength, h]
    have eq (m : Nat) : restrictMask (List.replicate m true) (List.replicate m true) =
        List.replicate m true := by
      induction m with
      | zero => rfl
      | succ m ih => unfold restrictMask at * <;> simp [List.replicate_succ]
    rw [eq, full g q r hq hr]

#print axioms colouredGap

theorem overConst (g : Net n m k) (c : Nat) (a : Int) :
    over g (fun _ : Paint n c => a) = (c : Int)^n * a := by
  induction g generalizing a with
  | root => simp [over, constSum, Int.pow_one]
  | leaf g v ih => simp only [over, constSum, ih, Int.pow_succ, Int.mul_assoc]
  | chord g u v ih => exact ih a

theorem unitMass (s : List Bool) (b : Bool) (h : 0 < s.length) :
    Counts28.mass (Counts28.tests s 0) b = 2^(s.length-1) := by
  induction s generalizing b with
  | nil => simp at h
  | cons a s ih =>
    by_cases e : 0 < s.length
    · have r : Counts28.tests (a :: s) 0 = (1,1) :: Counts28.tests s 0 := by
        cases a <;> simp [Counts28.tests]
      rw [r, Counts28.mass, ih _ e, ih _ e, List.length_cons,
        show s.length + 1 - 1 = s.length - 1 + 1 by omega, Int.pow_succ]
      simp only [Int.one_mul]
      omega
    · have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst s
      cases a <;> cases b <;> decide

theorem population (g : Net n m k) (c : Nat) (q : Bits n) (mask : List Bool)
    (h : mask.length = m) (hm : 0 < m) :
    coloured g c q mask 0 = (c : Int)^n * (2^k * 2^(m-1)) := by
  unfold coloured response
  rw [← overConst g]
  apply congrArg (over g)
  funext p
  have e : (restrictMask mask (same g p)).length = m := by simp [restrictMask,h]
  rw [partition g _ _ (by simp [Counts28.tests,e]), unitMass _ _ (by omega), e]

/-- Divide by population and multiply by 2^n to get the paper's mass.
This identity also holds for empty palettes, where division is invalid. -/
theorem normalized (g : Net n m k) (c : Nat) (q r : Bits n)
    (hq : total q = false) (hr : total r = true)
    (mask : List Bool) (h : mask.length = m) (hm : 0 < m) (x : Int) :
    (coloured g c q mask x - coloured g c r mask x) * 2^n * (c : Int)^(n-1) * 2^m =
    (if false ∈ mask then 0 else (-x)^m * 2^(n+1)) * coloured g c q mask 0 := by
  rw [colouredGap g c q r hq hr mask h, population g c q mask h hm]
  split
  · simp
  · have hn := (sizes g).2
    have step (a : Int) (d : Nat) (hd : 0 < d) : a^d = a^(d-1) * a := by
      rw [← Int.pow_succ, show (d-1).succ = d by omega]
    rw [step c n hn, step 2 m hm, Int.pow_succ (n := n)]
    ac_rfl

#print axioms population
#print axioms normalized
end Fiber29

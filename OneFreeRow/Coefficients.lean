module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomials with nonnegative coefficients

A small checker, made for evaluation by the kernel. The polynomials have eleven variables and are
homogeneous of degree `5` in `x 0, x 1, x 2`, homogeneous of degree `4` in `x 3, …, x 6` and of
degree at most `2` in `x 7, …, x 10`. Such a monomial is determined by its `index`, a sum of
weights. The checker replaces every variable by a power of `2`, so that a polynomial becomes one
integer, which has the coefficient of the monomial with index `k` in the block number `k` of `48`
bits. All coefficients are less than `2 ^ 47` in absolute value. Hence they are nonnegative if the
highest bit of every block is set after `2 ^ 47` has been added to every block.
-/

@[expose] public section

namespace OneFreeRow

/-- A coefficient with the list of the exponents. -/
abbrev Monomial := ℤ × List ℕ

/-- A polynomial with integer coefficients, not multiplied out. -/
inductive Poly where
  | ofList (l : List Monomial) : Poly
  | add (p q : Poly) : Poly
  | mul (l : List Monomial) (p : Poly) : Poly

namespace Poly

/-- A product of sums of monomials. -/
def prod (l : List (List Monomial)) : Poly := l.foldr mul (ofList [(1, [])])

/-- A sum of products of sums of monomials. -/
def sum (l : List (List (List Monomial))) : Poly :=
  l.foldr (fun f p ↦ add (prod f) p) (ofList [])

/-- The monomials with the opposite signs. -/
def neg (l : List Monomial) : List Monomial := l.map fun m ↦ (-m.1, m.2)

/-! ### The value -/

/-- The product of the powers of `x i, x (i + 1), …`. -/
noncomputable def power (x : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | i, e :: l => x i ^ e * power x (i + 1) l

/-- The value of a list of monomials. -/
noncomputable def value (x : ℕ → ℝ) (l : List Monomial) : ℝ :=
  (l.map fun m ↦ (m.1 : ℝ) * power x 0 m.2).sum

/-- The value of a polynomial. -/
noncomputable def eval (x : ℕ → ℝ) : Poly → ℝ
  | ofList l => value x l
  | add p q => eval x p + eval x q
  | mul l p => value x l * eval x p

section

variable (x : ℕ → ℝ)

theorem eval_add (p q : Poly) : eval x (add p q) = eval x p + eval x q := rfl

theorem eval_mul (l : List Monomial) (p : Poly) : eval x (mul l p) = value x l * eval x p := rfl

theorem eval_prod (l : List (List Monomial)) : eval x (prod l) = (l.map (value x)).prod := by
  induction l with
  | nil => simp [prod, eval, value, power]
  | cons f l ih => rw [prod, List.foldr_cons, eval_mul, ← prod, ih, List.map_cons, List.prod_cons]

theorem eval_sum (l : List (List (List Monomial))) :
    eval x (sum l) = (l.map fun f ↦ (f.map (value x)).prod).sum := by
  induction l with
  | nil => simp [sum, eval, value]
  | cons f l ih =>
    rw [sum, List.foldr_cons, eval_add, ← sum, ih, eval_prod, List.map_cons, List.sum_cons]

theorem value_neg (l : List Monomial) : value x (neg l) = -value x l := by
  induction l with
  | nil => simp [neg, value]
  | cons m l ih =>
    simp only [neg, value, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; ring

variable {x} (hx : ∀ i, 0 ≤ x i)
include hx

theorem power_nonneg (l : List ℕ) (i : ℕ) : 0 ≤ power x i l := by
  induction l generalizing i with
  | nil => exact zero_le_one
  | cons e l ih => exact mul_nonneg (pow_nonneg (hx i) e) (ih _)

theorem value_nonneg {l : List Monomial} (hl : l.all (fun m ↦ decide (0 ≤ m.1)) = true) :
    0 ≤ value x l := by
  refine List.sum_nonneg fun y hy ↦ ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
  have h := List.all_eq_true.mp hl m hm
  exact mul_nonneg (Int.cast_nonneg (of_decide_eq_true h)) (power_nonneg hx _ _)

end

/-! ### The checker -/

/-- The sum of the exponents times weights. -/
def weigh : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | w :: ws, e :: l => Nat.add (Nat.mul w e) (weigh ws l)

/-- The degree in `x 0, x 1, x 2`. -/
def degreeA (l : List ℕ) : ℕ := weigh [1, 1, 1] l

/-- The degree in `x 3, …, x 6`. -/
def degreeC (l : List ℕ) : ℕ := weigh [0, 0, 0, 1, 1, 1, 1] l

/-- The degree in `x 7, …, x 10`. -/
def degreeT (l : List ℕ) : ℕ := weigh [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] l

/-- The number of the block for the coefficient of a monomial. -/
def index (l : List ℕ) : ℕ := weigh [101, 606, 0, 1, 5, 25, 0, 3131, 9393, 28179, 84537] l

/-- The monomial has the degrees `a` and `c`, and at most `t` in the last variables. -/
def fits (a c t : ℕ) (l : List ℕ) : Bool :=
  Nat.beq (degreeA l) a && (Nat.beq (degreeC l) c && (Nat.ble (degreeT l) t && Nat.ble l.length 11))

/-- The largest degree in `x 7, …, x 10` in a list of monomials. -/
def maxDegreeT : List Monomial → ℕ
  | [] => 0
  | m :: l => Nat.max (degreeT m.2) (maxDegreeT l)

/-- All monomials have the degrees `a` and `c`, and at most `t` in the last variables. -/
def hasDegree : Poly → ℕ → ℕ → ℕ → Bool
  | ofList l, a, c, t => l.all fun m ↦ fits a c t m.2
  | add p q, a, c, t => hasDegree p a c t && hasDegree q a c t
  | mul [] _, _, _, _ => true
  | mul (m :: l) p, a, c, t =>
    Nat.ble (degreeA m.2) a && (Nat.ble (degreeC m.2) c && (Nat.ble (maxDegreeT (m :: l)) t &&
      ((m :: l).all (fun n ↦ fits (degreeA m.2) (degreeC m.2) (maxDegreeT (m :: l)) n.2) &&
        hasDegree p (Nat.sub a (degreeA m.2)) (Nat.sub c (degreeC m.2))
          (Nat.sub t (maxDegreeT (m :: l))))))

/-- The sum of the absolute values of the coefficients. -/
def sizeList : List Monomial → ℕ
  | [] => 0
  | m :: l => Nat.add m.1.natAbs (sizeList l)

/-- A bound for the sum of the absolute values of the coefficients. -/
def size : Poly → ℕ
  | ofList l => sizeList l
  | add p q => Nat.add (size p) (size q)
  | mul l p => Nat.mul (sizeList l) (size p)

/-- The coefficients in one number. -/
def codeList : List Monomial → ℤ
  | [] => 0
  | m :: l => m.1 * (Nat.pow 2 (Nat.mul 48 (index m.2)) : ℕ) + codeList l

/-- The coefficients in one number. -/
def code : Poly → ℤ
  | ofList l => codeList l
  | add p q => code p + code q
  | mul l p => codeList l * code p

/-- The highest bits of the first `n` blocks. -/
def highBits (n : ℕ) : ℕ :=
  Nat.mul (Nat.pow 2 47) (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 48 n)) 1) (Nat.sub (Nat.pow 2 48) 1))

/-- The highest bit of each of the first `n` blocks is set after adding `2 ^ 47` to every block. -/
def highBitsSet (n : ℕ) (z : ℤ) : Bool :=
  Nat.beq (Nat.land (z + (highBits n : ℕ)).toNat (highBits n)) (highBits n)

/-- The polynomial has the right degrees and only nonnegative coefficients. -/
def check (p : Poly) : Bool :=
  hasDegree p 5 4 2 && (Nat.ble (Nat.succ (size p)) (Nat.pow 2 47) && highBitsSet 172205 (code p))

end Poly

end OneFreeRow

end

namespace OneFreeRow.Poly

/-! ### Multiplying out -/

/-- The exponents of a product. -/
def addExponents : List ℕ → List ℕ → List ℕ
  | [], k => k
  | e :: l, [] => e :: l
  | e :: l, f :: k => (e + f) :: addExponents l k

/-- The products of all pairs. -/
def product (l k : List Monomial) : List Monomial :=
  l.flatMap fun m ↦ k.map fun n ↦ (m.1 * n.1, addExponents m.2 n.2)

/-- All monomials after multiplying out. -/
def expand : Poly → List Monomial
  | ofList l => l
  | add p q => expand p ++ expand q
  | mul l p => product l (expand p)

theorem weigh_addExponents (w l k : List ℕ) :
    weigh w (addExponents l k) = weigh w l + weigh w k := by
  induction w generalizing l k with
  | nil => simp [weigh]
  | cons a w ih =>
    cases l with
    | nil => simp [addExponents, weigh]
    | cons e l =>
      cases k with
      | nil => simp [addExponents, weigh]
      | cons f k => simp only [addExponents, weigh, ih, Nat.add_eq, Nat.mul_eq]; ring

theorem power_addExponents (x : ℕ → ℝ) (l k : List ℕ) (i : ℕ) :
    power x i (addExponents l k) = power x i l * power x i k := by
  induction l generalizing k i with
  | nil => simp [addExponents, power]
  | cons e l ih =>
    cases k with
    | nil => simp [addExponents, power]
    | cons f k => simp only [addExponents, power, ih, pow_add]; ring

theorem length_addExponents (l k : List ℕ) :
    (addExponents l k).length = max l.length k.length := by
  induction l generalizing k with
  | nil => simp [addExponents]
  | cons e l ih =>
    cases k with
    | nil => simp [addExponents]
    | cons f k => simp only [addExponents, List.length_cons, ih]; omega

section

variable {R : Type*} [CommRing R]

/-- The sum of the coefficients times the values of `g` at the exponents. -/
def total (g : List ℕ → R) (l : List Monomial) : R := (l.map fun m ↦ (m.1 : R) * g m.2).sum

variable (g : List ℕ → R)

theorem total_cons (m : Monomial) (l : List Monomial) :
    total g (m :: l) = m.1 * g m.2 + total g l := by
  simp [total]

theorem total_append (l k : List Monomial) : total g (l ++ k) = total g l + total g k := by
  simp [total]

theorem total_product (hg : ∀ l k, g (addExponents l k) = g l * g k) (l k : List Monomial) :
    total g (product l k) = total g l * total g k := by
  induction l with
  | nil => simp [product, total]
  | cons m l ih =>
    have h : total g (k.map fun n ↦ (m.1 * n.1, addExponents m.2 n.2))
        = m.1 * g m.2 * total g k := by
      rw [total, total, List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun n _ ↦ ?_)
      simp only [Function.comp_apply, hg]
      push_cast; ring
    rw [product, List.flatMap_cons, total_append, h, ← product, ih, total_cons, add_mul]

end

theorem eval_eq_total (x : ℕ → ℝ) (p : Poly) : eval x p = total (power x 0) (expand p) := by
  induction p with
  | ofList l => rfl
  | add p q ihp ihq => rw [eval, expand, total_append, ihp, ihq]
  | mul l p ih =>
    rw [eval, expand, total_product _ fun l k ↦ power_addExponents x l k 0, ih]
    rfl

theorem code_eq_total (p : Poly) :
    code p = total (fun l ↦ ((2 : ℤ) ^ 48) ^ index l) (expand p) := by
  have h (l : List Monomial) : codeList l = total (fun l ↦ ((2 : ℤ) ^ 48) ^ index l) l := by
    induction l with
    | nil => rfl
    | cons m l ih =>
      have h : ((Nat.pow 2 (Nat.mul 48 (index m.2)) : ℕ) : ℤ) = (2 ^ 48) ^ index m.2 := by
        rw [← pow_mul]; exact Nat.cast_pow 2 _
      simp only [codeList, total_cons, ih, h, Int.cast_id]
  induction p with
  | ofList l => exact h l
  | add p q ihp ihq => rw [code, expand, total_append, ihp, ihq]
  | mul l p ih =>
    rw [code, expand, total_product, ih, h]
    intro l k
    simp only [index, weigh_addExponents, pow_add]

theorem size_eq (p : Poly) : size p = sizeList (expand p) := by
  have happ (l k : List Monomial) : sizeList (l ++ k) = sizeList l + sizeList k := by
    induction l with
    | nil => simp [sizeList]
    | cons m l ih => simp only [List.cons_append, sizeList, ih, Nat.add_eq, add_assoc]
  have hmap (m : Monomial) (k : List Monomial) :
      sizeList (k.map fun n ↦ (m.1 * n.1, addExponents m.2 n.2)) = m.1.natAbs * sizeList k := by
    induction k with
    | nil => simp [sizeList]
    | cons n k ih => simp only [List.map_cons, sizeList, ih, Nat.add_eq, Int.natAbs_mul, mul_add]
  induction p with
  | ofList l => rfl
  | add p q ihp ihq => rw [size, expand, happ, ihp, ihq, Nat.add_eq]
  | mul l p ih =>
    rw [size, expand, ih, Nat.mul_eq]
    induction l with
    | nil => simp [product, sizeList]
    | cons m l ihl =>
      rw [product, List.flatMap_cons, happ, hmap, ← product, ← ihl, sizeList, Nat.add_eq, add_mul]

theorem fits_iff {a c t : ℕ} {l : List ℕ} : fits a c t l = true ↔
    degreeA l = a ∧ degreeC l = c ∧ degreeT l ≤ t ∧ l.length ≤ 11 := by
  simp only [fits, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]

theorem fits_of_mem_expand {p : Poly} {a c t : ℕ} (hp : hasDegree p a c t = true) :
    ∀ m ∈ expand p, fits a c t m.2 = true := by
  induction p generalizing a c t with
  | ofList l =>
    rw [hasDegree] at hp
    exact List.all_eq_true.mp hp
  | add p q ihp ihq =>
    rw [hasDegree, Bool.and_eq_true] at hp
    intro m hm
    exact (List.mem_append.mp hm).elim (ihp hp.1 m) (ihq hp.2 m)
  | mul l p ih =>
    cases l with
    | nil => simp [expand, product]
    | cons m₀ l =>
      simp only [hasDegree, Bool.and_eq_true, Nat.ble_eq] at hp
      obtain ⟨ha, hc, ht, hl, hp⟩ := hp
      intro m hm
      rw [expand, product] at hm
      obtain ⟨n, hn, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      obtain ⟨h₁, h₂, h₃, h₄⟩ := fits_iff.mp (List.all_eq_true.mp hl n hn)
      obtain ⟨k₁, k₂, k₃, k₄⟩ := fits_iff.mp (ih hp k hk)
      simp only [Nat.sub_eq] at k₁ k₂ k₃
      change fits a c t (addExponents n.2 k.2) = true
      rw [fits_iff, length_addExponents, degreeA, degreeC, degreeT, weigh_addExponents,
        weigh_addExponents, weigh_addExponents, ← degreeA, ← degreeA, ← degreeC, ← degreeC,
        ← degreeT, ← degreeT]
      omega

/-! ### The index determines the monomial -/

/-- The exponents of the monomial with the given index. -/
def exponents (k : ℕ) : List ℕ :=
  [k / 101 % 31 % 6, k / 101 % 31 / 6, 5 - k / 101 % 31 % 6 - k / 101 % 31 / 6,
    k % 101 % 5, k % 101 / 5 % 5, k % 101 / 25,
    4 - k % 101 % 5 - k % 101 / 5 % 5 - k % 101 / 25,
    k / 3131 % 3, k / 3131 / 3 % 3, k / 3131 / 9 % 3, k / 3131 / 27]

theorem power_eq_of_fits (x : ℕ → ℝ) {l : List ℕ} (hl : fits 5 4 2 l = true) :
    power x 0 l = power x 0 (exponents (index l)) ∧ index l < 172205 := by
  obtain ⟨hA, hC, hT, hlen⟩ := fits_iff.mp hl
  have hzero (w : List ℕ) (n : ℕ) : weigh w (List.replicate n 0) = 0 := by
    induction w generalizing n with
    | nil => simp [weigh]
    | cons a w ih => cases n <;> simp [weigh, List.replicate_succ, ih]
  have hone (i n : ℕ) : power x i (List.replicate n 0) = 1 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp [power, List.replicate_succ, ih]
  -- Fill up with zeros to eleven exponents.
  have hw (w : List ℕ) : weigh w (addExponents l (List.replicate 11 0)) = weigh w l := by
    rw [weigh_addExponents, hzero, add_zero]
  have hp : power x 0 (addExponents l (List.replicate 11 0)) = power x 0 l := by
    rw [power_addExponents, hone, mul_one]
  have hlen' : (addExponents l (List.replicate 11 0)).length = 11 := by
    rw [length_addExponents, List.length_replicate, max_eq_right hlen]
  rw [degreeA, ← hw] at hA
  rw [degreeC, ← hw] at hC
  rw [degreeT, ← hw] at hT
  rw [index, ← hw, ← hp]
  generalize addExponents l (List.replicate 11 0) = k at hA hC hT hlen' ⊢
  obtain ⟨a₀, a₁, a₂, c₀, c₁, c₂, c₃, t₀, t₁, t₂, t₃, rfl⟩ : ∃ a₀ a₁ a₂ c₀ c₁ c₂ c₃ t₀ t₁ t₂ t₃,
      k = [a₀, a₁, a₂, c₀, c₁, c₂, c₃, t₀, t₁, t₂, t₃] := by
    match k, hlen' with
    | [_, _, _, _, _, _, _, _, _, _, _], _ => exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
  generalize hi : weigh [101, 606, 0, 1, 5, 25, 0, 3131, 9393, 28179, 84537]
    [a₀, a₁, a₂, c₀, c₁, c₂, c₃, t₀, t₁, t₂, t₃] = i
  simp only [weigh, Nat.add_eq, Nat.mul_eq] at hA hC hT hi
  obtain ⟨c, hc⟩ : ∃ c, c = c₀ + 5 * c₁ + 25 * c₂ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = a₀ + 6 * a₁ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = t₀ + 3 * t₁ + 9 * t₂ + 27 * t₃ := ⟨_, rfl⟩
  have hc' : c < 101 := by omega
  have ha' : a < 31 := by omega
  have ht' : t < 55 := by omega
  obtain rfl : i = c + 101 * (a + 31 * t) := by omega
  clear hi
  refine ⟨?_, by omega⟩
  have e₁ : (c + 101 * (a + 31 * t)) % 101 = c := by omega
  have e₂ : (c + 101 * (a + 31 * t)) / 101 % 31 = a := by omega
  have e₃ : (c + 101 * (a + 31 * t)) / 3131 = t := by omega
  rw [exponents, e₁, e₂, e₃]
  have f₀ : a % 6 = a₀ := by omega
  have f₁ : a / 6 = a₁ := by omega
  have f₂ : 5 - a₀ - a₁ = a₂ := by omega
  have f₃ : c % 5 = c₀ := by omega
  have f₄ : c / 5 % 5 = c₁ := by omega
  have f₅ : c / 25 = c₂ := by omega
  have f₆ : 4 - c₀ - c₁ - c₂ = c₃ := by omega
  have f₇ : t % 3 = t₀ := by omega
  have f₈ : t / 3 % 3 = t₁ := by omega
  have f₉ : t / 9 % 3 = t₂ := by omega
  have f₁₀ : t / 27 = t₃ := by omega
  rw [f₀, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, f₁₀]

/-! ### Reading the blocks -/

/-- The sum of the coefficients of the monomials with index `k`. -/
def coefficient (l : List Monomial) (k : ℕ) : ℤ := total (fun e ↦ if index e = k then 1 else 0) l

theorem coefficient_cons (m : Monomial) (l : List Monomial) (k : ℕ) :
    coefficient (m :: l) k = m.1 * (if index m.2 = k then 1 else 0) + coefficient l k := by
  simp only [coefficient, total_cons, Int.cast_id]

theorem abs_coefficient_le (l : List Monomial) (k : ℕ) : |coefficient l k| ≤ sizeList l := by
  induction l with
  | nil => simp [coefficient, total, sizeList]
  | cons m l ih =>
    have h : |m.1 * (if index m.2 = k then 1 else 0)| ≤ (m.1.natAbs : ℤ) := by
      split_ifs <;> simp
    rw [coefficient_cons, sizeList, Nat.add_eq, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add h ih)

theorem total_eq_sum {R : Type*} [CommRing R] {g : List ℕ → R} {G : ℕ → R} {n : ℕ}
    {l : List Monomial} (hl : ∀ m ∈ l, g m.2 = G (index m.2) ∧ index m.2 < n) :
    total g l = ∑ k ∈ Finset.range n, (coefficient l k : R) * G k := by
  induction l with
  | nil => simp [coefficient, total]
  | cons m l ih =>
    obtain ⟨hm, hn⟩ := hl m List.mem_cons_self
    have h : ∑ k ∈ Finset.range n, (m.1 : R) * (if index m.2 = k then 1 else 0) * G k
        = m.1 * g m.2 := by
      rw [Finset.sum_eq_single_of_mem (index m.2) (Finset.mem_range.mpr hn), ite_eq_left rfl,
        mul_one, hm]
      intro k _ hk
      rw [ite_eq_right hk.symm, mul_zero, zero_mul]
    rw [total_cons, ih fun k hk ↦ hl k (List.mem_cons_of_mem m hk), ← h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coefficient_cons]
    push_cast; ring

/-- The bits of a number are the bits of its blocks. -/
theorem testBit_sum {d : ℕ → ℕ} (hd : ∀ k, d k < 2 ^ 48) {n i j : ℕ} (hi : i < n) (hj : j < 48) :
    (∑ k ∈ Finset.range n, d k * (2 ^ 48) ^ k).testBit (48 * i + j) = (d i).testBit j := by
  induction n generalizing d i with
  | zero => omega
  | succ n ih =>
    have h : ∑ k ∈ Finset.range (n + 1), d k * (2 ^ 48) ^ k
        = 2 ^ 48 * ∑ k ∈ Finset.range n, d (k + 1) * (2 ^ 48) ^ k + d 0 := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one]
      refine congrArg (· + d 0) (Finset.sum_congr rfl fun k _ ↦ ?_)
      ring
    rw [h, Nat.testBit_two_pow_mul_add _ (hd 0)]
    cases i with
    | zero => rw [mul_zero, zero_add, ite_eq_left hj]
    | succ i =>
      rw [ite_eq_right (by omega), show 48 * (i + 1) + j - 48 = 48 * i + j by omega]
      exact ih (d := fun k ↦ d (k + 1)) (fun k ↦ hd (k + 1)) (by omega)

theorem highBits_eq (n : ℕ) : highBits n = ∑ k ∈ Finset.range n, 2 ^ 47 * (2 ^ 48) ^ k := by
  rw [← Finset.mul_sum, Nat.geomSum_eq (m := 2 ^ 48) (by norm_num), ← pow_mul]
  rfl

theorem nonneg_of_highBitsSet {a : ℕ → ℤ} {n : ℕ} (ha : ∀ k, |a k| < 2 ^ 47)
    (h : highBitsSet n (∑ k ∈ Finset.range n, a k * (2 ^ 48) ^ k) = true) {i : ℕ} (hi : i < n) :
    0 ≤ a i := by
  have hd (k : ℕ) : ((a k + 2 ^ 47).toNat : ℤ) = a k + 2 ^ 47 :=
    Int.toNat_of_nonneg (by linarith [neg_abs_le (a k), ha k])
  have hd' (k : ℕ) : (a k + 2 ^ 47).toNat < 2 ^ 48 := by
    have h₁ := hd k
    have h₂ := (le_abs_self (a k)).trans_lt (ha k)
    omega
  have hsum : ∑ k ∈ Finset.range n, a k * (2 ^ 48) ^ k + (highBits n : ℤ)
      = ((∑ k ∈ Finset.range n, (a k + 2 ^ 47).toNat * (2 ^ 48) ^ k : ℕ) : ℤ) := by
    rw [highBits_eq, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_mul, hd k]
    push_cast; ring
  have hbit := congrArg (Nat.testBit · (48 * i + 47)) (Nat.eq_of_beq_eq_true h)
  rw [hsum, Int.toNat_natCast] at hbit
  change (_ &&& _ : ℕ).testBit _ = _ at hbit
  rw [Nat.testBit_and, testBit_sum (j := 47) hd' hi (by omega), highBits_eq,
    testBit_sum (d := fun _ ↦ 2 ^ 47) (j := 47) (fun _ ↦ by norm_num) hi (by omega),
    Nat.testBit_two_pow_self, Bool.and_true] at hbit
  have h₁ := Nat.ge_two_pow_of_testBit hbit
  have h₂ := hd i
  omega

/-- If the check succeeds, the polynomial is nonnegative at nonnegative arguments. -/
public theorem eval_nonneg {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {p : Poly} (hp : check p = true) :
    0 ≤ eval x p := by
  simp only [check, Bool.and_eq_true, Nat.ble_eq] at hp
  obtain ⟨hdeg, hsize, hbits⟩ := hp
  have hfit (m : Monomial) (hm : m ∈ expand p) := power_eq_of_fits x (fits_of_mem_expand hdeg m hm)
  rw [code_eq_total, total_eq_sum (G := fun k ↦ ((2 : ℤ) ^ 48) ^ k)
    fun m hm ↦ ⟨rfl, (hfit m hm).2⟩] at hbits
  simp only [Int.cast_id] at hbits
  rw [eval_eq_total, total_eq_sum (G := fun k ↦ power x 0 (exponents k)) hfit]
  refine Finset.sum_nonneg fun k hk ↦ mul_nonneg (Int.cast_nonneg ?_) (power_nonneg hx _ _)
  refine nonneg_of_highBitsSet (fun k ↦ ?_) hbits (Finset.mem_range.mp hk)
  have hsize' : sizeList (expand p) < 2 ^ 47 := by rw [← size_eq]; exact hsize
  exact (abs_coefficient_le _ k).trans_lt (by exact_mod_cast hsize')

end OneFreeRow.Poly

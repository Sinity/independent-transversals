module

public import ClearSets.FourRows.Goal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bound for one choice of labels

Let `k` rows have a conflict, with `d i` conflicts in the row `i`, and let `2 * h` be the sum of
these numbers. For fixed `h` a `Phi` is a sum `a + ∑ i, g (d i)` over the `k` rows. It is at most
`b` if there is a number `p` with `a + k * g x + p * (2 * h - k * x) ≤ b` for `1 ≤ x < k`: take the
mean over the `k` rows with `x = d i`.

* `slopesValid`: the test of these inequalities for all `k` and `h`.
* `value_le`: its meaning.
-/

@[expose] public section

open Finset Function

namespace ClearSets.FourRows

/-! ### The test -/

/-- The value `f x`. The kernel computes `x` first. -/
def force (x : Int) (f : Int → Bool) : Bool :=
  match x with
  | .ofNat 0 => f 0
  | .ofNat (m + 1) => f (.ofNat (m + 1))
  | .negSucc 0 => f (.negSucc 0)
  | .negSucc (m + 1) => f (.negSucc (m + 1))

/-- The value `f l`. The kernel computes the numbers in `l` first. -/
def forceList : List Int → (List Int → Bool) → Bool
  | [], f => f []
  | x :: l, f => force x fun x ↦ forceList l fun l ↦ f (x :: l)

/-- The value `f L`. The kernel computes the numbers in `L` first. -/
def forceLists : List (List Int) → (List (List Int) → Bool) → Bool
  | [], f => f []
  | l :: L, f => forceList l fun l ↦ forceLists L fun L ↦ f (l :: L)

/-- The number is not negative. -/
def nonneg : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

/-- The value of a polynomial with integer coefficients. -/
def intHorner (H : Int) : List Int → Int
  | [] => 0
  | a :: A => a + H * intHorner H A

/-- The value for the integer `t`. -/
def Coeff.at (t : Int) (a : Coeff) : Int := intHorner t a

/-- The sum of the multiples of `x * (x - 1) * … * (x - r + 1)`, which is `w` for the first `r`. -/
def starAt (x : Nat) : Nat → Nat → List Int → Int
  | _, _, [] => 0
  | w, r, g :: G => (w : Int) * g + starAt x (Nat.mul (Nat.sub x r) w) (r + 1) G

/-- The slopes for `k` rows with conflicts and `h`, `h + 1`, … conflicts. All numbers are multiplied
by `q`, and `c` is the factor of the bound. -/
def rowValid (n : Nat) (c q : Int) (base : List Int) (stars : List (List Int)) (k : Nat) :
    Nat → List Int → Bool
  | h, [] => Nat.blt (k * (k - 1)) (2 * h)
  | h, p :: l =>
      (force (q * (c * (quadruples (n - k) : Nat) - intHorner (2 * h : Nat) base)) fun D ↦
        force (c * p) fun s ↦
          forceList (stars.map fun A ↦ q * k * intHorner (2 * h : Nat) A) fun G ↦
            allBelow (k - 1) fun x ↦
              nonneg (D - (starAt (x + 1) (Nat.mul x (x + 1)) 2 G +
                s * ((2 * h : Nat) - (k * (x + 1) : Nat))))) &&
        rowValid n c q base stars k (h + 1) l

/-- The slopes for `k`, `k + 1`, …, `n` rows with conflicts. -/
def rowsValid (n : Nat) (c q : Int) (base : List Int) (stars : List (List Int)) :
    Nat → List (List Int) → Bool
  | k, [] => Nat.blt n k
  | k, l :: L => rowValid n c q base stars k ((k + 1) / 2) l && rowsValid n c q base stars (k + 1) L

/-- The test for all choices of labels from `n` rows. -/
def slopesValid (n : Nat) (c q : Int) (base : List Int) (stars : List (List Int))
    (slopes : List (List Int)) : Bool :=
  force c fun c ↦ forceList base fun base ↦ forceLists stars fun stars ↦
    (nonneg (q - 1) && nonneg (c * (quadruples n : Nat) - intHorner 0 base)) &&
      rowsValid n c q base stars 1 slopes

/-! ### Its meaning -/

lemma force_eq (x : ℤ) (f : ℤ → Bool) : force x f = f x := by
  rcases x with (_ | _) | (_ | _) <;> rfl

lemma forceList_eq (l : List ℤ) (f : List ℤ → Bool) : forceList l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => rw [forceList, force_eq, ih]

lemma forceLists_eq (L : List (List ℤ)) (f : List (List ℤ) → Bool) : forceLists L f = f L := by
  induction L generalizing f with
  | nil => rfl
  | cons l L ih => rw [forceLists, forceList_eq, ih]

lemma nonneg_iff {x : ℤ} : nonneg x = true ↔ 0 ≤ x := by cases x <;> simp [nonneg]

lemma starAt_smul (m : ℤ) (x w r : ℕ) (G : List ℤ) :
    starAt x w r (G.map (m * ·)) = m * starAt x w r G := by
  induction G generalizing w r with
  | nil => simp [starAt]
  | cons g G ih => rw [List.map_cons, starAt, starAt, ih]; ring

lemma rowValid_spec {n k h₀ : ℕ} {c q : ℤ} {base : List ℤ} {stars : List (List ℤ)} {l : List ℤ}
    (hl : rowValid n c q base stars k h₀ l = true) {h : ℕ} (h1 : h₀ ≤ h)
    (h2 : 2 * h ≤ k * (k - 1)) : ∃ p : ℤ, ∀ x : ℕ, 0 < x → x < k →
      q * k * starAt x (x.descFactorial 2) 2 (stars.map (intHorner (2 * h : ℕ))) +
        p * ((2 * h : ℕ) - (k * x : ℕ)) ≤
      q * (c * quadruples (n - k) - intHorner (2 * h : ℕ) base) := by
  induction l generalizing h₀ with
  | nil =>
    simp only [rowValid, Nat.blt_eq] at hl
    omega
  | cons p l ih =>
    rw [rowValid, Bool.and_eq_true] at hl
    rcases h1.eq_or_lt with rfl | h1
    · refine ⟨c * p, fun x hx hk ↦ ?_⟩
      have h3 := hl.1
      simp only [force_eq, forceList_eq, allBelow_iff, nonneg_iff] at h3
      have h4 := h3 (x - 1) (by omega)
      have e : (x - 1).mul x = x.descFactorial 2 := by
        simp [Nat.descFactorial]
      have e' : (stars.map fun A ↦ q * k * intHorner (2 * h₀ : ℕ) A) =
          (stars.map (intHorner (2 * h₀ : ℕ))).map (q * k * ·) := by
        rw [List.map_map]
        rfl
      rw [Nat.sub_add_cancel hx, e, e', starAt_smul] at h4
      exact sub_nonneg.mp h4
    · exact ih hl.2 h1

lemma rowsValid_spec {n k₀ : ℕ} {c q : ℤ} {base : List ℤ} {stars : List (List ℤ)}
    {L : List (List ℤ)} (hL : rowsValid n c q base stars k₀ L = true) {k : ℕ} (h1 : k₀ ≤ k)
    (h2 : k ≤ n) : ∃ l, rowValid n c q base stars k ((k + 1) / 2) l = true := by
  induction L generalizing k₀ with
  | nil =>
    simp only [rowsValid, Nat.blt_eq] at hL
    omega
  | cons l L ih =>
    rw [rowsValid, Bool.and_eq_true] at hL
    rcases h1.eq_or_lt with rfl | h1
    exacts [⟨l, hL.1⟩, ih hL.2 h1]

/-! ### The value -/

lemma Coeff.eval_int (t : ℤ) (a : Coeff) : a.eval (t : ℝ) = (a.at t : ℤ) := by
  induction a with
  | nil => simp [Coeff.eval, Coeff.at, intHorner]
  | cons x a ih =>
    rw [Coeff.eval, ih]
    simp [Coeff.at, intHorner]

lemma horner_int (t H : ℤ) (A : List Coeff) :
    horner (t : ℝ) (H : ℝ) A = (intHorner H (A.map (Coeff.at t)) : ℤ) := by
  induction A with
  | nil => simp [horner, intHorner]
  | cons a A ih =>
    rw [horner, ih, Coeff.eval_int, List.map_cons, intHorner]
    push_cast
    ring

lemma fall_nat (r x : ℕ) : fall r (x : ℝ) = (x.descFactorial r : ℕ) := by
  induction r with
  | zero => simp [fall]
  | succ r ih =>
    rw [fall, prod_range_succ, ← fall, ih, Nat.descFactorial_succ]
    rcases Nat.lt_or_ge x r with h | h
    · simp [Nat.descFactorial_of_lt h]
    · rw [Nat.cast_mul, Nat.cast_sub h, mul_comm]

lemma starValue_int {I : Type*} [Fintype I] (t : ℤ) {H : ℤ} (d : I → ℕ)
    (hd : ∑ i, (d i : ℝ) = H) (r : ℕ) (As : List (List Coeff)) :
    starValue (t : ℝ) (fun i ↦ (d i : ℝ)) r As = ∑ i, ((starAt (d i) ((d i).descFactorial r) r
      ((As.map fun A ↦ A.map (Coeff.at t)).map (intHorner H)) : ℤ) : ℝ) := by
  induction As generalizing r with
  | nil => simp [starValue, starAt]
  | cons A As ih =>
    rw [starValue, ih, hd, horner_int, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [List.map_cons, List.map_cons, starAt, fall_nat]
    push_cast [Nat.descFactorial_succ]
    rfl

/-! ### One conflict graph -/

variable {I V : Type*} [Fintype V] {S : System I V} [Fintype I]

/-- The numbers of conflicts are the degrees of a graph. -/
lemma exists_degrees (x : I → V) : ∃ (d : I → ℕ) (h : ℕ), (∀ i, hits S x i = d i) ∧
    ∑ i, d i = 2 * h ∧ (∀ i, d i < #{i | 0 < d i} ∨ d i = 0) ∧
    free S x + #{i | 0 < d i} = Fintype.card I := by
  classical
  let G : SimpleGraph I :=
    { Adj := fun i j ↦ S.c (x i) (x j) = 1
      symm := ⟨fun i j h ↦ (S.c_symm _ _).trans h⟩
      loopless := ⟨fun i h ↦ by simp [S.c_self] at h⟩ }
  have hd (i : I) : hits S x i = G.degree i := by
    rw [hits, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
    push_cast
    refine sum_congr rfl fun j _ ↦ ?_
    rcases S.c_eq (x i) (x j) with h | h <;> simp [G, h]
  refine ⟨fun i ↦ G.degree i, #G.edgeFinset, hd, G.sum_degrees_eq_twice_card_edges, fun i ↦ ?_, ?_⟩
  · refine (Nat.eq_zero_or_pos (G.degree i)).symm.imp_left fun h ↦ ?_
    change G.degree i < #{i | 0 < G.degree i}
    rw [← G.card_neighborFinset_eq_degree]
    refine card_lt_card ⟨fun j hj ↦ ?_, fun h1 ↦ ?_⟩
    · rw [G.mem_neighborFinset] at hj
      exact mem_filter.mpr ⟨mem_univ _, (G.degree_pos_iff_exists_adj j).mpr ⟨i, hj.symm⟩⟩
    · have := h1 (mem_filter.mpr ⟨mem_univ i, h⟩)
      simp at this
  · rw [free, ← card_univ, ← card_filter_add_card_filter_not (s := univ)
      fun i ↦ ∀ j, S.c (x i) (x j) = 0]
    congr 2
    ext i
    simp only [mem_filter, mem_univ, true_and, G.degree_pos_iff_exists_adj, not_forall]
    exact exists_congr fun j ↦ by rcases S.c_eq (x i) (x j) with h | h <;> simp [G, h]

/-- **The bound for one choice of labels.** -/
theorem value_le {φ : Phi} {t : ℤ} {c : ℕ} {q : ℤ} {slopes : List (List ℤ)}
    (h : slopesValid (Fintype.card I) (16 * c) q (φ.base.map (Coeff.at t))
      (φ.stars.map fun A ↦ A.map (Coeff.at t)) slopes = true) (x : I → V) :
    φ.value t (hits S x) ≤ 16 * c * quadruples (free S x) := by
  obtain ⟨d, e, hd, he, hk, hu⟩ := exists_degrees (S := S) x
  simp only [slopesValid, force_eq, forceList_eq, forceLists_eq, Bool.and_eq_true, nonneg_iff] at h
  obtain ⟨⟨hq, h0⟩, h⟩ := h
  set base := φ.base.map (Coeff.at t)
  set stars := φ.stars.map fun A ↦ A.map (Coeff.at t)
  have hH : ∑ i, (d i : ℝ) = ((2 * e : ℕ) : ℤ) := by exact_mod_cast he
  have value : φ.value t (hits S x) = ((intHorner (2 * e : ℕ) base + ∑ i, starAt (d i)
      ((d i).descFactorial 2) 2 (stars.map (intHorner (2 * e : ℕ))) : ℤ) : ℝ) := by
    rw [show hits S x = fun i ↦ (d i : ℝ) from funext hd, Phi.value, hH, horner_int,
      starValue_int t d hH]
    push_cast
    rfl
  rw [value]
  set P : Finset I := {i | 0 < d i} with hP
  set G := stars.map (intHorner (2 * e : ℕ))
  have zero (G : List ℤ) (r : ℕ) : starAt 0 0 r G = 0 := by
    induction G generalizing r with
    | nil => rfl
    | cons g G ih => simp [starAt, ih]
  have onP : ∑ i, starAt (d i) ((d i).descFactorial 2) 2 G =
      ∑ i ∈ P, starAt (d i) ((d i).descFactorial 2) 2 G := by
    refine (sum_filter_of_ne fun i _ hi ↦ Nat.pos_of_ne_zero fun h ↦ hi ?_).symm
    rw [h]
    exact zero G 2
  have sumP : ∑ i ∈ P, d i = 2 * e := by
    rw [← he]
    exact sum_filter_of_ne fun i _ hi ↦ Nat.pos_of_ne_zero hi
  rw [onP]
  suffices intHorner (2 * e : ℕ) base + ∑ i ∈ P, starAt (d i) ((d i).descFactorial 2) 2 G ≤
      16 * c * quadruples (free S x) by exact_mod_cast this
  rcases P.eq_empty_or_nonempty with hP0 | hP0
  · rw [hP0, sum_empty] at sumP
    rw [hP0, card_empty, add_zero] at hu
    rw [hP0, sum_empty, add_zero, ← sumP, hu, Nat.cast_zero]
    linarith [h0]
  have hk0 : 0 < #P := hP0.card_pos
  obtain ⟨l, hl⟩ := rowsValid_spec h (k := #P) hk0 (by omega)
  have lt (i : I) (hi : i ∈ P) : 0 < d i ∧ d i < #P := by
    have h1 := (mem_filter.mp hi).2
    exact ⟨h1, (hk i).resolve_right h1.ne'⟩
  have low : #P ≤ 2 * e := by
    rw [← sumP, card_eq_sum_ones]
    exact sum_le_sum fun i hi ↦ (lt i hi).1
  have high : 2 * e ≤ #P * (#P - 1) := by
    rw [← sumP, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i hi ↦ Nat.le_sub_one_of_lt (lt i hi).2
  obtain ⟨p, hp⟩ := rowValid_spec hl (h := e) (by omega) high
  have h1 := sum_le_sum fun i hi ↦ hp (d i) (lt i hi).1 (lt i hi).2
  have sumZ : ∑ i ∈ P, ((#P * d i : ℕ) : ℤ) = #P * (2 * e : ℕ) := by
    rw [← sumP]
    push_cast
    rw [mul_sum]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sumZ, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, sub_self, mul_zero, add_zero,
    show Fintype.card I - #P = free S x by omega] at h1
  have hkq : (0 : ℤ) < q * #P := mul_pos (by linarith) (by exact_mod_cast hk0)
  refine le_of_mul_le_mul_left ?_ hkq
  linarith

end ClearSets.FourRows

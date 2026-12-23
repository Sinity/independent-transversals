module

public import ClearSets.FourRows.Bound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomials in the numbers of conflicts

One label is drawn from each row. Let `h i` be the number of conflicts of the label of the row `i`
and `H` the sum of these numbers. A `Phi` is a sum of multiples of `H ^ j` and of
`H ^ j * ∑ i, h i * (h i - 1) * … * (h i - r + 1)` for `r ≥ 2`.

* `Phi.goal`: its mean as a polynomial of products of conflict indicators.
* `first_goal`: the meaning of the goal.
* `le_expect_of`: a certificate and a bound for each choice give the bound for the mean.
-/

@[expose] public section

open Finset Function

namespace ClearSets.FourRows

/-! ### The goal -/

/-- The product of a polynomial with `H`, collected up to permutations of the places. -/
structure Step where
  poly : Poly
  perms : List (Nat × Nat)
  word : List Nat

/-- Each polynomial in the list is the product of the one before it with `H`. The first one is `p`,
with the names below `r`. -/
def Step.valid (n : Size) : Nat → Poly → List Step → Bool
  | _, _, [] => true
  | r, p, s :: l => (p.low r 1 && (n.room r && n.room (n.next r))) &&
      (cancels n.names s.perms s.word (Poly.hits n r p ++ Poly.smul [-1] s.poly) &&
        valid n (n.next (n.next r)) s.poly l)

/-- The coefficients of `H ^ j` in `base`. The list number `r - 2` in `stars` has the coefficients
of `H ^ j * ∑ i, h i * (h i - 1) * … * (h i - r + 1)`. -/
structure Phi where
  base : List Coeff
  stars : List (List Coeff)

/-- A sum of multiples. -/
def combine : List Coeff → List Poly → Poly
  | a :: A, p :: P => Poly.smul a p ++ combine A P
  | _, _ => []

/-- The products of `p` with the powers of `H`. -/
def powers (p : Poly) (l : List Step) : List Poly := p :: l.map Step.poly

/-- The part of the goal for `stars`. -/
def starGoal (n : Size) : Nat → List (List Coeff) → List (List Step) → Poly
  | r, A :: As, L :: Ls => combine A (powers (.star n r) L) ++ starGoal n (r + 1) As Ls
  | _, _, _ => []

/-- The condition for `stars`. -/
def starValid (n : Size) : Nat → List (List Coeff) → List (List Step) → Bool
  | _, [], _ => true
  | _, _ :: _, [] => false
  | r, A :: As, L :: Ls => (Nat.blt r n.names && Nat.ble A.length (L.length + 1)) &&
      (Step.valid n (r + 1) (.star n r) L && starValid n (r + 1) As Ls)

namespace Phi

/-- The mean minus `c * n * (n - 1) * (n - 2) * (n - 3)`. -/
def goal (φ : Phi) (n : Size) (c : Nat) (base : List Step) (stars : List (List Step)) : Poly :=
  combine φ.base (powers [([1], [])] base) ++
    (starGoal n 2 φ.stars stars ++ [(.falling n 4 [-(c : Int)], [])])

/-- The condition for the steps. -/
def valid (φ : Phi) (n : Size) (base : List Step) (stars : List (List Step)) : Bool :=
  Nat.ble φ.base.length (base.length + 1) &&
    (Step.valid n 0 [([1], [])] base && starValid n 2 φ.stars stars)

end Phi

/-! ### Its value -/

/-- A polynomial in `H`. -/
noncomputable def horner (t H : ℝ) : List Coeff → ℝ
  | [] => 0
  | a :: A => a.eval t + H * horner t H A

/-- The part of the value for `stars`. -/
noncomputable def starValue {I : Type*} [Fintype I] (t : ℝ) (h : I → ℝ) :
    ℕ → List (List Coeff) → ℝ
  | _, [] => 0
  | r, A :: As => (∑ i, fall r (h i)) * horner t (∑ i, h i) A + starValue t h (r + 1) As

/-- The value for the numbers of conflicts `h`. -/
noncomputable def Phi.value {I : Type*} [Fintype I] (φ : Phi) (t : ℝ) (h : I → ℝ) : ℝ :=
  horner t (∑ i, h i) φ.base + starValue t h 2 φ.stars

variable {I V : Type*} [Fintype V] {S : System I V} {K : ℕ} [NeZero K] {t : ℝ}
variable [Fintype I] [DecidableEq I] {n : Size}

/-- The products with the powers of `H`. -/
lemma first_combine (hn : n.Fits S K t) {l : List Step} {r : ℕ} {p : Poly}
    (h : Step.valid n r p l = true) {A : List Coeff} (hA : A.length ≤ l.length + 1)
    (W : (I → V) → ℝ) :
    first S (fun (f : Fin K ↪ I) x ↦ eval S t (combine A (powers p l)) (fun q ↦ x (f q.2)) * W x) =
      first S fun (f : Fin K ↪ I) x ↦
        eval S t p (fun q ↦ x (f q.2)) * (horner t (∑ i, hits S x i) A * W x) := by
  induction l generalizing r p A W with
  | nil =>
    match A, hA with
    | [], _ => simp [combine, eval_nil, horner]
    | [a], _ =>
      simp only [combine, powers, List.map_nil, List.append_nil, eval_smul, horner, mul_zero,
        add_zero]
      exact congrArg _ (funext fun f ↦ funext fun x ↦ by ring)
  | cons s l ih =>
    match A with
    | [] => simp [combine, eval_nil, horner]
    | a :: A =>
      simp only [Step.valid, Bool.and_eq_true] at h
      obtain ⟨⟨hp, hr, hr1⟩, hs, h⟩ := h
      rw [hn.2.1] at hs
      have h1 := ih h (A := A) (by simpa using hA) W
      rw [← first_eq_of_cancels hn.2.2 hs, first_hits hn hr hr1 hp] at h1
      have e : combine (a :: A) (powers p (s :: l)) =
          Poly.smul a p ++ combine A (powers s.poly l) := rfl
      simp only [e, eval_append, eval_smul, add_mul, first_add, h1, horner]
      rw [← first_add]
      exact congrArg _ (funext fun f ↦ funext fun x ↦ by ring)

lemma first_starGoal (hn : n.Fits S K t) {As : List (List Coeff)} {Ls : List (List Step)} {r : ℕ}
    (h : starValid n r As Ls = true) :
    first S (fun (f : Fin K ↪ I) x ↦ eval S t (starGoal n r As Ls) fun q ↦ x (f q.2)) =
      first S fun (_ : Fin K ↪ I) x ↦ starValue t (hits S x) r As := by
  induction As generalizing Ls r with
  | nil => simp [starGoal, eval_nil, starValue]
  | cons A As ih =>
    cases Ls with
    | nil => simp [starValid] at h
    | cons L Ls =>
      simp only [starValid, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
      obtain ⟨⟨hr, hA⟩, hL, h⟩ := h
      rw [hn.2.1] at hr
      have h1 := first_combine hn hL hA fun _ ↦ 1
      rw [first_star hn hr] at h1
      simp only [mul_one] at h1
      simp only [starGoal, eval_append, first_add, h1, ih h, starValue]

/-- **The meaning of the goal.** -/
theorem first_goal (hn : n.Fits S K t) {φ : Phi} {base : List Step} {stars : List (List Step)}
    (h : φ.valid n base stars = true) (c : ℕ) :
    first S (fun (f : Fin K ↪ I) x ↦ eval S t (φ.goal n c base stars) fun q ↦ x (f q.2)) =
      first S fun (_ : Fin K ↪ I) x ↦ φ.value t (hits S x) +
        -(c * ∏ r ∈ range 4, ((Fintype.card I : ℝ) - r)) := by
  simp only [Phi.valid, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hA, hL, h⟩ := h
  have h1 := first_combine hn hL hA fun _ ↦ 1
  simp only [mul_one, eval_const, Coeff.eval_singleton, Int.cast_one, one_mul] at h1
  simp only [Phi.goal, Phi.value, eval_append, first_add, h1, first_starGoal hn h, eval_const,
    Coeff.eval_falling, Coeff.eval_singleton, ← hn.1]
  rw [add_assoc]
  refine congrArg _ (congrArg _ (congrArg _ (funext fun _ ↦ funext fun _ ↦ ?_)))
  push_cast
  ring

/-! ### The bound for the mean -/

/-- **A certificate gives a bound for the mean.** -/
theorem le_expect_of (hn : n.Fits S K t) (hI : K ≤ Fintype.card I) (ht : 0 ≤ t) (half : Half S)
    {φ : Phi} {base : List Step} {stars : List (List Step)} (h : φ.valid n base stars = true)
    {c : ℕ} (hc : 0 < c) (low : (φ.goal n c base stars).low K 1 = true) {blocks : List Poly}
    (checks : ∀ p ∈ blocks, ∃ terms perms word, certifies n terms p perms word = true)
    {perms : List (ℕ × ℕ)} {word : List ℕ}
    (sum : cancels K perms word
      (blocks.flatten ++ Poly.smul [-1] (φ.goal n c base stars)) = true)
    (bound : ∀ x, φ.value t (hits S x) ≤ 16 * c * quadruples (free S x)) :
    ((Fintype.card I).choose 4 : ℝ) / 16 ≤ expect S.prob fun x ↦ ((free S x).choose 4 : ℝ) := by
  have total : 0 ≤ S.mean fun _ (y : Place K → V) ↦ eval S t blocks.flatten y := by
    clear sum
    induction blocks with
    | nil => simp [eval, System.mean, System.label, expect]
    | cons p l ih =>
      simp only [List.flatten_cons, eval_append, S.mean_add]
      obtain ⟨terms, perms, word, hp⟩ := checks p List.mem_cons_self
      exact add_nonneg (mean_goal_nonneg hn hI ht half hp)
        (ih fun p h1 ↦ checks p (.tail _ h1))
  have h0 := (isMean_mean S).eval_eq_zero (S := S) (t := t) hn.2.2 sum
  simp only [eval_append, eval_smul, Coeff.eval_singleton, S.mean_add, S.mean_mul_left] at h0
  have h1 : 0 ≤ S.mean fun _ (y : Place K → V) ↦ eval S t (φ.goal n c base stars) y := by
    push_cast at h0
    linarith
  rw [mean_eq_first low, first_goal hn h] at h1
  have four (u : ℕ) : (u.choose 4 : ℝ) = 1 / 24 * quadruples u := by
    have h := Nat.descFactorial_eq_factorial_mul_choose u 4
    have e : u.descFactorial 4 = quadruples u := by
      simp only [Nat.descFactorial, quadruples, Nat.sub_zero]
      ring
    rw [e] at h
    rw [h]
    push_cast [Nat.factorial]
    ring
  have all : ∏ r ∈ range 4, ((Fintype.card I : ℝ) - r) = quadruples (Fintype.card I) := by
    rw [cast_quadruples]
    simp [prod_range_succ]
  simp only [four, expect_mul_left]
  suffices (quadruples (Fintype.card I) : ℝ) / 16 ≤
      expect S.prob fun x ↦ (quadruples (free S x) : ℝ) by linarith
  obtain ⟨N, hN, e⟩ := first_const (S := S) (K := K) fun x ↦
    16 * c * (quadruples (free S x) : ℝ) + -(c * quadruples (Fintype.card I))
  rw [all] at h1
  have h2 := h1.trans (sum_le_sum fun f _ ↦ expect_mono S fun x ↦ add_le_add_left (bound x) _)
  have h3 := nonneg_of_mul_nonneg_right (h2.trans_eq e) (hN hI)
  rw [expect_add, expect_mul_left, expect_const] at h3
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  refine le_of_mul_le_mul_left ?_ hc'
  linarith

end ClearSets.FourRows

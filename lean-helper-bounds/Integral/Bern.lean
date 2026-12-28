import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A verified test for nonnegativity of a polynomial in two variables on a closed
rectangle: all tensor Bernstein coefficients are nonnegative. -/
namespace Integral

/-- Value of a list of coefficients, constant term first, under a valuation of the entries. -/
noncomputable def ev {M : Type*} (φ : M → ℝ) : List M → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => φ c + x * ev φ p x

/-- Homogeneous value, the sum of c_k x^k y^(n-k) for n+1 coefficients. -/
noncomputable def hom {M : Type*} (φ : M → ℝ) : List M → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: p, x, y => φ c * y ^ p.length + x * hom φ p x y

section
variable {M : Type*} (add : M → M → M) (z : M) (sm : ℤ → M → M)

/-- Multiply by a y + b x, given the previous coefficient. -/
def line (a b : ℤ) : M → List M → List M
  | c, [] => [sm b c]
  | c, d :: p => add (sm b c) (sm a d) :: line a b d p

def zipAdd : List M → List M → List M
  | a :: p, b :: q => add a b :: zipAdd p q
  | _, _ => []

/-- Coefficients of c (N(x+y))^n, as n+1 entries. -/
def pow1 (N : ℤ) (c : M) : ℕ → List M
  | 0 => [c]
  | n+1 => line add sm N N z (pow1 N c n)

/-- Bernstein form on [a/N,b/N], without binomial normalization. -/
def bern (N a b : ℤ) : List M → List M
  | [] => []
  | c :: p => zipAdd add (pow1 add z sm N c p.length) (line add sm a b z (bern N a b p))

variable {add z sm} {φ : M → ℝ} (ha : ∀ a b, φ (add a b) = φ a + φ b) (hz : φ z = 0)
  (hs : ∀ (c : ℤ) a, φ (sm c a) = c * φ a)
include ha hs

omit ha hs in
theorem line_length (a b : ℤ) (p : List M) : ∀ c, (line add sm a b c p).length = p.length + 1 := by
  induction p with
  | nil => intro c; rfl
  | cons d p ih => intro c; simp [line, ih]

theorem hom_line (a b : ℤ) (x y : ℝ) (p : List M) : ∀ c, hom φ (line add sm a b c p) x y =
    b * φ c * y ^ p.length + (a*y+b*x) * hom φ p x y := by
  induction p with
  | nil => intro c; simp [line, hom, hs]
  | cons d p ih =>
    intro c
    simp only [line, hom, ih, ha, hs, line_length, List.length_cons]
    ring

omit hs in
theorem hom_zip (x y : ℝ) (p : List M) : ∀ q : List M, p.length = q.length →
    hom φ (zipAdd add p q) x y = hom φ p x y + hom φ q x y ∧
      (zipAdd add p q).length = p.length := by
  induction p with
  | nil => intro q h; cases q <;> simp_all [zipAdd, hom]
  | cons a p ih =>
    intro q h
    cases q with
    | nil => simp at h
    | cons b q =>
      have h' : p.length = q.length := by simpa using h
      obtain ⟨e, l⟩ := ih q h'
      simp only [zipAdd, hom, e, l, ha, List.length_cons, h']
      exact ⟨by ring, trivial⟩

include hz in
theorem hom_pow1 (N : ℤ) (x y : ℝ) (c : M) (n : ℕ) :
    hom φ (pow1 add z sm N c n) x y = φ c * (N*(x+y))^n ∧
      (pow1 add z sm N c n).length = n+1 := by
  induction n with
  | zero => simp [pow1, hom]
  | succ n ih =>
    simp only [pow1, hom_line ha hs, line_length, ih, hz]
    refine ⟨?_, trivial⟩
    ring

include hz in
theorem hom_bern (N a b : ℤ) (t : ℝ) (p : List M) :
    (bern add z sm N a b p).length = p.length ∧
    (N*(b-a)) * hom φ (bern add z sm N a b p) (N*t-a) (b-N*t) =
      (N*(b-a))^p.length * ev φ p t := by
  induction p with
  | nil => simp [bern, hom, ev]
  | cons c p ih =>
    obtain ⟨l, e⟩ := ih
    obtain ⟨e1, l1⟩ := hom_pow1 ha hz hs N (N*t-a) (b-N*t) c p.length
    have l2 := line_length (add := add) (sm := sm) a b (bern add z sm N a b p) z
    obtain ⟨e3, l3⟩ := hom_zip (φ := φ) ha (N*t-a) (b-N*t) _ _ (l1.trans (by rw [l2, l]))
    refine ⟨l3.trans l1, ?_⟩
    simp only [bern, ev, List.length_cons]
    rw [e3, e1, hom_line ha hs, hz]
    linear_combination (t*(N*(b-a))) * e

omit ha hs in
theorem hom_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : List M) (h : ∀ c ∈ p, 0 ≤ φ c) :
    0 ≤ hom φ p x y := by
  induction p with
  | nil => exact le_rfl
  | cons c p ih =>
    simp only [hom]
    have := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    have := h c List.mem_cons_self
    positivity

include hz in
theorem ev_nonneg {N a b : ℤ} {t : ℝ} (hN : 0 < N) (hab : a < b) (h1 : a ≤ N*t) (h2 : N*t ≤ b)
    (p : List M) (h : ∀ c ∈ bern add z sm N a b p, 0 ≤ φ c) : 0 ≤ ev φ p t := by
  have w : (0:ℝ) < N*(b - a) :=
    mul_pos (by exact_mod_cast hN) (sub_pos.mpr (by exact_mod_cast hab))
  have e := (hom_bern ha hz hs N a b t p).2
  have n := hom_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2) _ h
  by_contra! c
  have := mul_neg_of_pos_of_neg (pow_pos w p.length) c
  have := mul_nonneg w.le n
  linarith
end

abbrev val (c : ℤ) : ℝ := c

/-- Coefficient lists in the inner variable. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: addL p q

def scaleL (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)

theorem ev_addL (x : ℝ) : ∀ p q, ev val (addL p q) x = ev val p x + ev val q x
  | [], q => by simp [addL, ev]
  | a :: p, [] => by simp [addL, ev]
  | a :: p, b :: q => by simp only [addL, ev, ev_addL x p q, val]; push_cast; ring

theorem ev_scaleL (x : ℝ) (c : ℤ) (p : List ℤ) : ev val (scaleL c p) x = c * ev val p x := by
  induction p with
  | nil => simp [scaleL, ev]
  | cons a p ih =>
    simp only [scaleL, List.map_cons, ev] at ih ⊢
    rw [ih]
    simp only [val]
    push_cast
    ring

/-- Value of a polynomial in f with coefficients polynomials in t. -/
noncomputable def ev2 (P : List (List ℤ)) (f t : ℝ) : ℝ := ev (fun c => ev val c t) P f

/-- The test on [fa/100,fb/100] × [ta/10000,tb/10000]. -/
def box (P : List (List ℤ)) (fa fb ta tb : ℤ) : Bool :=
  (bern addL [] scaleL 100 fa fb P).all fun c =>
    (bern (· + ·) 0 (· * ·) 10000 ta tb c).all fun x => decide (0 ≤ x)

theorem box_nonneg {P : List (List ℤ)} {fa fb ta tb : ℤ} (h : box P fa fb ta tb)
    (hf : fa < fb) (ht : ta < tb) {f t : ℝ} (f1 : fa ≤ 100*f) (f2 : 100*f ≤ fb)
    (t1 : ta ≤ 10000*t) (t2 : 10000*t ≤ tb) : 0 ≤ ev2 P f t := by
  refine ev_nonneg (add := addL) (z := []) (sm := scaleL) (φ := fun c => ev val c t) (N := 100)
    (ev_addL t) rfl (ev_scaleL t) (by norm_num) hf (by exact_mod_cast f1) (by exact_mod_cast f2)
    P fun c hc => ?_
  refine ev_nonneg (add := (· + ·)) (z := 0) (sm := (· * ·)) (φ := val) (N := 10000)
    (fun a b => by simp [val]) (by simp [val]) (fun a b => by simp [val]) (by norm_num) ht
    (by exact_mod_cast t1) (by exact_mod_cast t2) c fun x hx => ?_
  have := (List.all_eq_true.mp ((List.all_eq_true.mp h) c hc)) x hx
  exact Int.cast_nonneg (of_decide_eq_true this)

end Integral

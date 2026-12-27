import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four rows, stability: the inequalities

The local inequality for one conflict (Lemma 4.1), the budget of the missing mass (Lemma 3.1), and
their sum over a finite family of conflicts. `Stability/Host.lean` applies this to a system.
-/

noncomputable section
namespace Q4
open Finset

/-- On one conflict, the common masses are bounded by both endpoint loads.
The four load signs follow from these bounds. -/
theorem edge (a b c d p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpa : p ≤ a) (hpc : p ≤ c)
    (hqb : q ≤ b) (hqd : q ≤ d) :
    5 * (p*(a+c) + q*(b+d) + (p*(b+d) + q*(a+c))/2) / 12 ≤
      (a+c-(b+d))^2 / 4 + 5*(a*b+c*d)/12 + (p*(b+d) + q*(a+c))/2 - p*q/3 := by
  -- With h = p-q and y = a+c-(b+d), the square terms below give
  -- 24(6y² - 17hy + 14h²). The residual products work for either sign of h.
  have hx := mul_nonneg (sub_nonneg.mpr hpa) (sub_nonneg.mpr hqb)
  have hz := mul_nonneg (sub_nonneg.mpr hpc) (sub_nonneg.mpr hqd)
  have hr := mul_nonneg hp (add_nonneg (sub_nonneg.mpr hpa) (sub_nonneg.mpr hpc))
  have hs := mul_nonneg hq (add_nonneg (sub_nonneg.mpr hqb) (sub_nonneg.mpr hqd))
  linarith only [hx, hz, hr, hs, sq_nonneg (12*(a+c-(b+d))-17*(p-q)), sq_nonneg (p-q)]

/-- Edges of a weighted K₄ on the four rows, in lexicographic order. -/
structure Links where
  e12 : ℝ
  e13 : ℝ
  e14 : ℝ
  e23 : ℝ
  e24 : ℝ
  e34 : ℝ

namespace Links
variable (x : Links)
def E := x.e12 + x.e13 + x.e14 + x.e23 + x.e24 + x.e34
def M := x.e12*x.e34 + x.e13*x.e24 + x.e14*x.e23
def Δ := 4 - x.E
def δ₁ := 2 - (x.e12 + x.e13 + x.e14)
def δ₂ := 2 - (x.e12 + x.e23 + x.e24)
def δ₃ := 2 - (x.e13 + x.e23 + x.e34)
def δ₄ := 2 - (x.e14 + x.e24 + x.e34)
def rowSq := x.δ₁^2 + x.δ₂^2 + x.δ₃^2 + x.δ₄^2
def edgeSq := x.e12^2 + x.e13^2 + x.e14^2 + x.e23^2 + x.e24^2 + x.e34^2
def G (W Q : ℝ) := 6 - 2*x.E + x.M + W - Q/2

theorem rowSum : x.δ₁ + x.δ₂ + x.δ₃ + x.δ₄ = 2*x.Δ := by
  unfold δ₁ δ₂ δ₃ δ₄ Δ E
  ring

theorem opposite : x.edgeSq - 2*x.M = x.rowSq - x.Δ^2 := by
  unfold edgeSq M rowSq δ₁ δ₂ δ₃ δ₄ Δ E
  ring

theorem rowBound (h₁ : 0 ≤ x.δ₁) (h₂ : 0 ≤ x.δ₂)
    (h₃ : 0 ≤ x.δ₃) (h₄ : 0 ≤ x.δ₄) : x.rowSq ≤ 4*x.Δ^2 := by
  have h := congrArg (fun z : ℝ => z^2) x.rowSum
  unfold rowSq
  linarith only [h, mul_nonneg h₁ (add_nonneg h₂ (add_nonneg h₃ h₄)),
    mul_nonneg h₂ (add_nonneg h₃ h₄), mul_nonneg h₃ h₄]
end Links

/-- I, J, K and L integrate αβ, f+g, (α+f)(β+g) and (f+g)(p+q). -/
theorem budgetIntegrated (x : Links) (W Q D I J K L : ℝ)
    (h₁ : 0 ≤ x.δ₁) (h₂ : 0 ≤ x.δ₂) (h₃ : 0 ≤ x.δ₃) (h₄ : 0 ≤ x.δ₄)
    (hW : 2*W-Q = x.E-K) (hI : I ≤ x.edgeSq) (hJ : J ≤ 2*x.Δ-x.rowSq/2)
    (hL : L = 2*D) (gain : L ≤ I+J-K) :
    D + x.Δ*(1-x.Δ)/2 ≤ x.G W Q := by
  unfold Links.G
  have he : x.Δ = 4-x.E := rfl
  linarith only [he, x.opposite, x.rowBound h₁ h₂ h₃ h₄, hW, hI, hJ, hL, gain]

/-- An unordered conflict given one orientation. The two unused rows have
loads a,c and b,d respectively. w includes the product of endpoint masses. -/
structure Link where
  w : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  p : ℝ
  q : ℝ
  α : ℝ
  β : ℝ
  f : ℝ
  g : ℝ
  hw : 0 ≤ w
  hp : 0 ≤ p
  hq : 0 ≤ q
  pa : p ≤ a
  pc : p ≤ c
  qb : q ≤ b
  qd : q ≤ d
  hf : 0 ≤ f
  hg : 0 ≤ g
  left : α + f + a + b = 1
  right : β + g + c + d = 1

namespace Link
variable (x : Link)

def wedge := (x.a+x.b+x.c+x.d)/2
def path := x.a*x.d+x.b*x.c
def star := x.a*x.b+x.c*x.d
def prod := (x.a+x.b)*(x.c+x.d)
def squares := x.a^2+x.b^2+x.c^2+x.d^2
def extn := x.p*(x.b+x.d)+x.q*(x.a+x.c)
def tri := x.p*(x.a+x.c)+x.q*(x.b+x.d)+x.extn/2
def charge := x.extn/2-x.p*x.q/3

/-- Eliminate y² before summing, retaining the square moment separately. -/
theorem pay :
    5*(x.w*x.tri) + x.w*x.star + 12*(x.w*x.path) ≤
    3*(x.w*x.squares) + 6*(x.w*x.prod) + 12*(x.w*x.charge) := by
  unfold tri star path squares prod charge extn
  linarith only [mul_le_mul_of_nonneg_left
    (edge _ _ _ _ _ _ x.hp x.hq x.pa x.pc x.qb x.qd) x.hw]

theorem gain :
    x.w + x.w*x.prod + x.w*((x.f+x.g)*(x.p+x.q)) ≤
    2*(x.w*x.wedge) + x.w*(x.α*x.β) + x.w*(x.f+x.g) := by
  have h : 1 + x.prod + (x.f+x.g)*(x.p+x.q) ≤
      2*x.wedge + x.α*x.β + (x.f+x.g) := by
    unfold prod wedge
    rw [show x.α = 1-x.f-x.a-x.b by linarith only [x.left],
        show x.β = 1-x.g-x.c-x.d by linarith only [x.right]]
    linarith only [mul_nonneg x.hf x.hg,
      mul_le_mul_of_nonneg_left (add_le_add x.pc x.qd) x.hf,
      mul_le_mul_of_nonneg_left (add_le_add x.pa x.qb) x.hg]
  linarith only [mul_le_mul_of_nonneg_left h x.hw]

theorem charge_nonneg : 0 ≤ x.charge := by
  unfold charge extn
  linarith only [mul_nonneg x.hp x.hq,
    mul_le_mul_of_nonneg_left (add_le_add x.qb x.qd) x.hp,
    mul_le_mul_of_nonneg_left (add_le_add x.pa x.pc) x.hq]

theorem path_le : 2*(x.w*x.path) ≤ x.w*x.squares := by
  unfold path squares
  linarith only [mul_nonneg x.hw (sq_nonneg (x.a-x.d)),
    mul_nonneg x.hw (sq_nonneg (x.b-x.c))]

theorem star_nonneg : 0 ≤ x.star :=
  add_nonneg (mul_nonneg (x.hp.trans x.pa) (x.hq.trans x.qb))
    (mul_nonneg (x.hp.trans x.pc) (x.hq.trans x.qd))

theorem common_le : x.p+x.q ≤ x.wedge := by
  unfold wedge
  linarith only [x.pa, x.pc, x.qb, x.qd]
end Link

variable {ι : Type*} {s : Finset ι} {x : ι → Link}
  {W T H A Q D c₄ C P₂ F : ℝ} {e : Links}

/-- Identities from counting paths by their middle edge, stars by their
three edges and triangles by their three edges, plus two graph estimates. -/
structure Counts (s : Finset ι) (x : ι → Link) (W T H A Q c₄ : ℝ) : Prop where
  wedge : ∑ i ∈ s, (x i).w * (x i).wedge = W
  common : ∑ i ∈ s, (x i).w * ((x i).p+(x i).q) = 3*T
  path : ∑ i ∈ s, (x i).w * (x i).path = H
  star : ∑ i ∈ s, (x i).w * (x i).star = 3*A
  prod : ∑ i ∈ s, (x i).w * (x i).prod = Q
  squares : ∑ i ∈ s, (x i).w * (x i).squares ≤ W-3*A
  tree : -c₄ ≤ H+A - ∑ i ∈ s, (x i).w * (x i).charge

structure Deficits (s : Finset ι) (x : ι → Link) (e : Links) (T D : ℝ) : Prop where
  d1 : 0 ≤ e.δ₁
  d2 : 0 ≤ e.δ₂
  d3 : 0 ≤ e.δ₃
  d4 : 0 ≤ e.δ₄
  mass : ∑ i ∈ s, (x i).w = e.E
  rect : ∑ i ∈ s, (x i).w * ((x i).α*(x i).β) ≤ e.edgeSq
  cauchy : ∑ i ∈ s, (x i).w * ((x i).f+(x i).g) ≤ 2*e.Δ-e.rowSq/2
  twice : ∑ i ∈ s, (x i).w * (((x i).f+(x i).g)*((x i).p+(x i).q)) = 2*D
  tri : ∑ i ∈ s, (x i).w * (x i).tri = 3*T-D

theorem globalGain (h : Counts s x W T H A Q c₄) (b : Deficits s x e T D) :
    D + e.Δ*(1-e.Δ)/2 ≤ e.G W Q := by
  have g := sum_le_sum (s := s) fun i _ => (x i).gain
  simp only [sum_add_distrib, ← mul_sum, h.wedge, h.prod, b.mass] at g
  apply budgetIntegrated e W Q D _ _ (e.E-(2*W-Q)) _ b.d1 b.d2 b.d3 b.d4
    (by ring) b.rect b.cauchy b.twice
  linarith only [g]

/-- Retain both gains. The bound holds even outside the small-deficit range. -/
theorem refined (h : Counts s x W T H A Q c₄) (b : Deficits s x e T D)
    (hc : C = W-T) (hexp : P₂ = 6-2*e.E+e.M+C+c₄) :
    7*D/12 + e.Δ*(1-e.Δ)/2 ≤ P₂+C/4 := by
  have pay := sum_le_sum (s := s) fun i _ => (x i).pay
  simp only [sum_add_distrib, ← mul_sum, b.tri, h.star, h.path, h.prod] at pay
  have g := globalGain h b
  unfold Links.G at g
  linarith only [pay, g, h.squares, h.tree, hc, hexp]

theorem wedge_bounds (h : Counts s x W T H A Q c₄) :
    0 ≤ T ∧ 3*T ≤ W := by
  rw [← h.wedge]
  have ht := sum_nonneg (s := s) fun i _ =>
    mul_nonneg (x i).hw (add_nonneg (x i).hp (x i).hq)
  constructor
  · linarith only [ht, h.common]
  · rw [← h.common]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (x i).common_le (x i).hw

/-- This branch needs no integrated deficit assumptions. -/
theorem large (h : Counts s x W T H A Q c₄)
    (hc : C = W-T) (hexp : P₂ = 6-2*e.E+e.M+C+c₄)
    (hm : 0 ≤ e.M) (hd : 1 ≤ e.Δ) : 0 ≤ P₂ := by
  have path := sum_le_sum (s := s) fun i _ => (x i).path_le
  rw [← mul_sum, h.path] at path
  have star := sum_nonneg (s := s) fun i _ => mul_nonneg (x i).hw (x i).star_nonneg
  rw [h.star] at star
  have charge := sum_nonneg (s := s) fun i _ => mul_nonneg (x i).hw (x i).charge_nonneg
  obtain ⟨ht, hw⟩ := wedge_bounds h
  unfold Links.Δ at hd
  linarith only [path, star, charge, h.tree, h.squares, ht, hw, hc, hexp, hm, hd]

theorem quarter (h : Counts s x W T H A Q c₄)
    (hc : C = W-T) (hexp : P₂ = 6-2*e.E+e.M+C+c₄)
    (hm : 0 ≤ e.M) (small : e.Δ < 1 → Deficits s x e T D)
    (hf : F = 2+2*e.Δ+C+P₂) :
    -C/4 ≤ P₂ ∧ 2+2*e.Δ+3*C/4 ≤ F := by
  suffices hh : -C/4 ≤ P₂ from ⟨hh, by linarith only [hf, hh]⟩
  rcases le_or_gt 1 e.Δ with hd | hd
  · obtain ⟨ht, hw⟩ := wedge_bounds h
    linarith only [large h hc hexp hm hd, hc, ht, hw]
  · have b := small hd
    have d0 : 0 ≤ e.Δ := by linarith only [e.rowSum, b.d1, b.d2, b.d3, b.d4]
    have t0 := sum_nonneg (s := s) fun i _ => mul_nonneg (x i).hw
      (mul_nonneg (add_nonneg (x i).hf (x i).hg) (add_nonneg (x i).hp (x i).hq))
    linarith only [refined h b hc hexp, t0, b.twice, mul_nonneg d0 (sub_nonneg.mpr hd.le)]

end Q4
end

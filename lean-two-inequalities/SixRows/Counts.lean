import Bound
noncomputable section
namespace Six
open Finset
variable {R : Type*} [Fintype R] [DecidableEq R]

def τ (z : ℝ) := max 0 (z-1)
def ρ (x : R → ℝ) (e : R → R → ℝ) (δ : ℝ) (i j : R) :=
  max 0 (e i j - 1 + x i + x j - δ)
def X (x : R → ℝ) := ∑ i, (x i)^2

/-- Count inputs from (3), (5), and (4) after absorbing the omitted light link.
Only one surviving heavy link's bonus is used at a time. -/
structure Estimates (Z x : R → ℝ) (e : R → R → ℝ) (δ : ℝ) : Prop where
  single : ∀ r i j, i ≠ j → i ≠ r → j ≠ r →
    6+5*(δ-x r)+(δ-x r)^2-(∑ k ∈ univ.erase r, (x k+e r k)^2)/2+
      (τ (e i j))^2 ≤ Z r
  five : ∀ r i j, i ≠ j →
    30+9*δ+13/5*δ^2-3/2*X x+2*(τ (e i j))^2 ≤ ∑ k ∈ univ.erase r, Z k
  four : ∀ o i, i ≠ o → 1/2 ≤ x o →
    let J := (univ.erase o).erase i
    24+14*δ-(6+2*δ)*(∑ j ∈ J, x j)+4*δ^2-X x/2 ≤ ∑ j ∈ J, Z j

structure Counts (Z x : R → ℝ) (e : R → R → ℝ) (δ : ℝ) : Prop extends Estimates Z x e δ where
  six : Fintype.card R = 6
  nn : ∀ i, 0 ≤ x i
  en : ∀ i j, 0 ≤ e i j
  sym : ∀ i j, e i j = e j i
  deg : ∀ i, ∑ j ∈ univ.erase i, e i j = 2-x i
  total : ∑ i, x i = 2*δ

variable {Z x : R → ℝ} {e : R → R → ℝ} {δ : ℝ}
namespace Counts
variable (h : Counts Z x e δ)
include h
lemma cap (i : R) : x i ≤ 2 := by
  have := sum_nonneg (s := univ.erase i) (fun j _ ↦ h.en i j)
  rw [h.deg] at this
  linarith

lemma pair {i j : R} (hij : i ≠ j) : x i + x j ≤ 2*δ ∧ e i j + x i ≤ 2 := by
  have hx := single_le_sum (f := x) (fun k _ ↦ h.nn k)
    (show j ∈ univ.erase i from mem_erase.mpr ⟨hij.symm,mem_univ _⟩)
  rw [sum_erase_eq_sub (mem_univ i),h.total] at hx
  have he := single_le_sum (f := e i) (fun k _ ↦ h.en i k)
    (show j ∈ univ.erase i from mem_erase.mpr ⟨hij.symm,mem_univ _⟩)
  rw [h.deg] at he
  constructor <;> linarith

lemma triple {i j k : R} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    x i + x j + x k ≤ 2*δ ∧ e i j + e i k + x i ≤ 2 := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hk : k ∈ (univ.erase i).erase j :=
    mem_erase.mpr ⟨hjk.symm,mem_erase.mpr ⟨hik.symm,mem_univ _⟩⟩
  have hx := single_le_sum (f := x) (fun l _ ↦ h.nn l) hk
  have he := single_le_sum (f := e i) (fun l _ ↦ h.en i l) hk
  rw [sum_erase_eq_sub hj,sum_erase_eq_sub (mem_univ i),h.total] at hx
  rw [sum_erase_eq_sub hj,h.deg] at he
  constructor <;> linarith

lemma rs (i j : R) : ρ x e δ i j = ρ x e δ j i := by
  unfold ρ; rw [h.sym i j]; congr 1; ring

lemma r1 {i j : R} (hij : i ≠ j) : ρ x e δ i j ≤ 1 := by
  have h' := (h.pair hij.symm).2
  rw [h.sym j i] at h'
  unfold ρ
  exact max_le (by norm_num) (by linarith [(h.pair hij).1,(h.pair hij).2])

lemma matching {i j k : R} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : 0 < ρ x e δ i j) : ρ x e δ i k = 0 := by
  obtain ⟨a,b⟩ := h.triple hij hik hjk
  unfold ρ at *
  apply max_eq_left
  rcases lt_max_iff.mp hp with g|g <;> linarith [h.nn i]

lemma rowSum (r : R) : (∑ i ∈ univ.erase r, (x i+e r i)) = 2*(1+(δ-x r)) := by
  rw [sum_add_distrib,h.deg,sum_erase_eq_sub (mem_univ r),h.total]; ring

lemma singleBound {r i j : R} {C : ℝ} (hij : i ≠ j) (hi : i ≠ r) (hj : j ≠ r)
    (hc : 0 ≤ C) (hm : ∀ k, k ≠ r → (ρ x e δ r k)^2 ≤ C) :
    5+3*(δ-x r)-C+(τ (e i j))^2 ≤ Z r := by
  let f (k : R) := x k+e r k
  let s := 1+(δ-x r)
  let U := univ.erase r
  have hs : ∑ k ∈ U, f k = 2*s := h.rowSum r
  have nn (k : R) : 0 ≤ f k := add_nonneg (h.nn _) (h.en _ _)
  have bound : ∑ k ∈ U, (f k)^2 ≤ 2*s^2+2*C := by
    by_cases hle : ∀ k ∈ U, f k ≤ s
    · have hq := sum_le_sum (s := U) (fun k hk ↦
        show (f k)^2 ≤ s*f k by rw [sq]; exact mul_le_mul_of_nonneg_right (hle k hk) (nn k))
      rw [← mul_sum,hs] at hq
      linarith
    push Not at hle
    obtain ⟨k,hk,hk'⟩ := hle
    have hh := sum_sq_le_sq_sum_of_nonneg (s := U.erase k) (f := f) (fun l _ ↦ nn l)
    rw [sum_erase_eq_sub hk,sum_erase_eq_sub hk,hs] at hh
    have he : ρ x e δ r k = f k - s := by
      unfold ρ; unfold f s at *; rw [max_eq_right (by linarith)]; ring
    have hq := hm k (mem_erase.mp hk).1
    rw [he] at hq
    linarith
  unfold f s U at bound
  linarith only [bound,h.single r i j hij hi hj]

lemma credit {r i j : R} (hij : i ≠ j) (hi : i ≠ r) (hj : j ≠ r) :
    (ρ x e δ i j)^2 ≤ (τ (e i j))^2 + 2*max 0 (δ-x r) := by
  have hh := (h.triple hij hi hj).1
  have hb := h.r1 hij
  have ha : 0 ≤ ρ x e δ i j := le_max_left _ _
  have hn : 0 ≤ τ (e i j) := le_max_left _ _
  have hu : ρ x e δ i j - τ (e i j) ≤ max 0 (δ-x r) := by
    unfold ρ τ

    have := le_max_right (0:ℝ) (δ-x r)
    have ht := le_max_left (0:ℝ) (δ-x r)
    rw [sub_le_iff_le_add]
    apply max_le <;> linarith [le_max_right (0:ℝ) (e i j-1),le_max_left (0:ℝ) (e i j-1)]
  rcases le_total (ρ x e δ i j) (τ (e i j)) with hle|hle
  · nlinarith [le_max_left (0:ℝ) (δ-x r)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hb)]

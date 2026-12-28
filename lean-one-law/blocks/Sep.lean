import Fix
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Mul

/-!
# Exact marginals

Theorem 7.1 of the paper with the exact marginals on the blocks, by separation of convex sets.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
attribute [-instance] instDecidableEqProd

namespace Sys
variable {R L : Type*} [Fintype R] [Fintype L] (S : Sys R L)

lemma M_dep {Bl : Finset R} {F : (R → L) → ℝ} (h : Dep Bl F) (y : R → L) : S.M Bl F y = F y := by
  unfold M
  rw [← S.E_const (F y)]
  congr 1; funext z
  exact h _ _ fun r hr => piecewise_eq_of_mem _ _ _ hr

/-- the density of a law on the words of a block -/
def dens (Λ : (R → L) → ℝ) (Bl : Finset R) (y : R → L) : ℝ :=
  (∑ x, Λ x * ind (∀ r ∈ Bl, x r = y r)) / ∏ r ∈ Bl, S.α r (y r)

lemma dens_dep (Λ : (R → L) → ℝ) (Bl : Finset R) : Dep Bl (S.dens Λ Bl) := fun y y' h => by
  unfold dens
  rw [prod_congr rfl fun r hr => by rw [h r hr]]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [ind_congr (forall_congr' fun r => forall_congr' fun hr => by rw [h r hr])]

lemma dens_E (αp : ∀ r t, 0 < S.α r t) (Λ : (R → L) → ℝ) {Bl : Finset R} {h : (R → L) → ℝ}
    (hd : Dep Bl h) : S.E (fun y => S.dens Λ Bl y * h y) = ∑ x, Λ x * h x := by
  have p0 : ∀ y : R → L, 0 < ∏ r ∈ Bl, S.α r (y r) := fun y => prod_pos fun r _ => αp _ _
  have e : ∀ x, S.E (fun y => ind (∀ r ∈ Bl, y r = x r) * (h y / ∏ r ∈ Bl, S.α r (y r))) = h x :=
    fun x => by
      have d : Dep Bl fun y => h y / ∏ r ∈ Bl, S.α r (y r) := fun y y' h1 => by
        beta_reduce; rw [hd y y' h1, prod_congr rfl fun r hr => by rw [h1 r hr]]
      rw [S.E_pin', S.M_dep d]
      exact mul_div_cancel₀ _ (p0 x).ne'
  calc S.E (fun y => S.dens Λ Bl y * h y)
      = ∑ x, Λ x * S.E (fun y => ind (∀ r ∈ Bl, y r = x r) * (h y / ∏ r ∈ Bl, S.α r (y r))) := by
        unfold E dens
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [div_mul_eq_mul_div, sum_mul, sum_div, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [ind_congr (show (∀ r ∈ Bl, x r = y r) ↔ ∀ r ∈ Bl, y r = x r from
          forall_congr' fun r => forall_congr' fun _ => eq_comm)]
        ring
    _ = _ := sum_congr rfl fun x _ => by rw [e]

end Sys

/-- a system of blocks with a density for every block, as in Theorem 7.1 -/
structure Bas (k : ℕ) (K δ : ℝ) (R V L : Type*) [Fintype R] [Fintype L] extends Net R V L where
  S : Sys R L
  d : ℝ
  d0 : 0 < d
  θ : R → L → ℝ
  f : V → (R → L) → ℝ
  hα : ∀ r t, S.α r t = 1 / (2 * d)
  θ0 : ∀ r t, 0 ≤ θ r t
  θ1 : ∀ r t, θ r t ≤ 1
  size : ∀ v, (univ.filter fun r => β r = v).card ≤ k
  tot : ∀ r t, ((univ.filter fun q : R × L => X r t q.1 q.2).card : ℝ) ≤ θ r t * d
  deg : ∀ r t r', ((univ.filter fun q : R × L => X r t q.1 q.2 ∧ q.1 = r').card : ℝ) ≤ δ * d
  f0 : ∀ v y, 0 ≤ f v y
  fK : ∀ v y, f v y ≤ K
  f1 : ∀ v, S.E (f v) = 1
  fd : ∀ v, Dep (univ.filter fun r => β r = v) (f v)
  marg : ∀ v r, β r = v → ∀ z, S.M {r} (f v) z ≤ 1
  en : ∀ v, ∀ T ⊆ univ.filter (fun r => β r = v), T.Nonempty →
    (1 / 2) ^ T.card * S.E (fun y => S.M T (f v) y ^ 2 * ∏ r ∈ T, Wt (θ r (y r))) ≤ 1387 / 2000

variable {R V L : Type*} [Fintype R] [Fintype V] [Fintype L]

/-- the input for the process -/
def Bas.inp {k : ℕ} {K δ s : ℝ} (I : Bas k K δ R V L) (k1 : 1 ≤ k) (K1 : 1 ≤ K)
    (hs : s = 1 / (1000000 * k)) (g : V → (R → L) → ℝ) (D : V → Finset (R → L))
    (gd : ∀ v, Dep (univ.filter fun r => I.β r = v) (g v))
    (hD : ∀ v, I.S.Adm (univ.filter fun r => I.β r = v) (I.f v) (g v) s (D v)) :
    Inp k (2 * (K + 1)) (s / 2) δ R V L :=
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have k0 : (0 : ℝ) < k := by linarith
  have s0 : 0 < s := by rw [hs]; positivity
  have s2 : s ≤ 1 / 1000000 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have P := fun v => I.S.fx_props (I.f0 v) (I.f1 v) (I.fK v) K1 (I.fd v) (gd v) s0 (by linarith)
    (hD v)
  { I.toNet with
    S := I.S
    d := I.d
    d0 := I.d0
    θ := I.θ
    F := fun v => I.S.fx (I.f v) (g v) s (D v)
    hα := I.hα
    θ0 := I.θ0
    θ1 := I.θ1
    size := I.size
    tot := I.tot
    deg := I.deg
    F0 := fun v => (P v).1
    F1 := fun v => (P v).2.1
    FM := fun v => (P v).2.2.1
    Fd := fun v => (P v).2.2.2.1
    Fη := fun v => (P v).2.2.2.2.1
    marg := fun v r hr z => by
      refine ((P v).2.2.2.2.2 {r} z).trans ?_
      have h1 := I.marg v r hr z
      have h2 : (1 + 4 * s) * (I.S.M {r} (I.f v) z + s) ≤ (1 + 4 * s) * (1 + s) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3 : s * 12 ≤ 1 / (80000 * k) := by
        rw [hs, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      refine h2.trans ?_
      nlinarith
    en := fun v T hT hne => by
      have hW : ∀ y : R → L, 0 ≤ ∏ r ∈ T, Wt (I.θ r (y r)) ∧
          ∏ r ∈ T, Wt (I.θ r (y r)) ≤ 2 ^ T.card := fun y => by
        have h := fun r => Wt_bounds (I.θ0 r (y r)) (I.θ1 r (y r))
        refine ⟨prod_nonneg fun r _ => by linarith [(h r).1], ?_⟩
        rw [← prod_const]
        exact prod_le_prod₀ (fun r _ => by linarith [(h r).1]) fun r _ => by linarith [(h r).2]
      have half : (1 / 2 : ℝ) ^ T.card * 2 ^ T.card = 1 := by rw [← mul_pow]; norm_num
      have hp : (0 : ℝ) < (1 / 2) ^ T.card := by positivity
      have pt : ∀ y, I.S.M T (I.S.fx (I.f v) (g v) s (D v)) y ^ 2 * ∏ r ∈ T, Wt (I.θ r (y r))
          ≤ (1 + 4 * s) ^ 2 * (I.S.M T (I.f v) y ^ 2 * ∏ r ∈ T, Wt (I.θ r (y r))
            + 2 ^ T.card * (2 * s * I.S.M T (I.f v) y + s ^ 2)) := fun y => by
        have h1 := (P v).2.2.2.2.2 T y
        have h2 : 0 ≤ I.S.M T (I.S.fx (I.f v) (g v) s (D v)) y := I.S.M_nonneg (P v).1 _ _
        have h3 : 0 ≤ I.S.M T (I.f v) y := I.S.M_nonneg (I.f0 v) _ _
        have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2 h1 2) (hW y).1
        have h5 := mul_le_mul_of_nonneg_left (hW y).2
          (by positivity : 0 ≤ (1 + 4 * s) ^ 2 * (2 * s * I.S.M T (I.f v) y + s ^ 2))
        rw [mul_pow] at h4
        linarith
      have h1 := I.S.E_mono pt
      have h2 : I.S.E (I.S.M T (I.f v)) = 1 := by
        have := I.S.E_tower T (I.f v) (g := fun _ => 1) (dep_const _ _)
        simp only [mul_one] at this
        exact this.trans (I.f1 v)
      rw [I.S.E_smul, I.S.E_add, I.S.E_smul, I.S.E_add, I.S.E_smul, I.S.E_const,
        show I.S.E (fun y => I.S.M T (I.f v) y) = 1 from h2] at h1
      have h3 := I.en v T hT hne
      have h4 := mul_le_mul_of_nonneg_left h1 hp.le
      refine h4.trans ?_
      have h5 : (1 / 2 : ℝ) ^ T.card * ((1 + 4 * s) ^ 2 * (I.S.E (fun y => I.S.M T (I.f v) y ^ 2
          * ∏ r ∈ T, Wt (I.θ r (y r))) + 2 ^ T.card * (2 * s * 1 + s ^ 2)))
          = (1 + 4 * s) ^ 2 * ((1 / 2) ^ T.card * I.S.E (fun y => I.S.M T (I.f v) y ^ 2
          * ∏ r ∈ T, Wt (I.θ r (y r))) + (2 * s + s ^ 2)) := by
        linear_combination (1 + 4 * s) ^ 2 * (2 * s + s ^ 2) * half
      rw [h5]
      have h6 : (1 + 4 * s) ^ 2 ≤ 1001 / 1000 := by nlinarith
      have h7 : 2 * s + s ^ 2 ≤ 1 / 100000 := by nlinarith
      have h8 := mul_le_mul_of_nonneg_left (add_le_add h3 h7) (sq_nonneg (1 + 4 * s))
      have h9 := mul_le_mul_of_nonneg_right h6 (by norm_num : (0 : ℝ) ≤ 1387 / 2000 + 1 / 100000)
      refine h8.trans (h9.trans (by norm_num)) }

end
end Thick

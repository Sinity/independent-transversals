import Block

/-!
# States, one round, invariants

`Net` is the system of conflicts between the blocks. A `State` before round `i` consists of the
labels `w` of the filled rows, the rounds `ρ` and the weights `c` of the labels. The filled rows are
those with `ρ r < i`. A rejected block gets the round `T` for the rows that it tried to fill.
`Inv` lists what is kept: (J1), (J2), (J3), (J4) of the paper and bounds for `c` and for degrees.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function
open scoped Classical
noncomputable section

/-- conflicts between blocks, with an order of the blocks -/
structure Net (R V L : Type*) where
  β : R → V
  X : R → L → R → L → Prop
  symm : ∀ r x s y, X r x s y → X s y r x
  out : ∀ r x s y, X r x s y → β r ≠ β s
  rk : V → ℕ
  inj : Injective rk

/-- state before a round -/
structure State (R L : Type*) where
  w : R → L
  ρ : R → ℕ
  c : R → L → ℝ

/-- filled rows before round `i` -/
def State.A {R L : Type*} [Fintype R] (s : State R L) (i : ℕ) : Finset R :=
  univ.filter fun r => s.ρ r < i

/-- the constants -/
structure Cst where
  (k T : ℕ)
  (K H η₁ η₂ K' ζ ε lam D l p : ℝ)
  ξ : ℕ → ℝ
  k1 : 1 ≤ k
  hT : (T : ℝ) * ε = 1
  ε0 : 0 < ε
  ζ0 : 0 < ζ
  ζ1 : ζ ≤ 1 / 10
  εζ : 100 * ε ≤ ζ
  η0 : 0 < η₁
  η1 : η₁ ≤ 1
  η20 : 0 < η₂
  η21 : η₂ ≤ η₁
  KK : K ≤ K' * η₁
  K1 : 1 ≤ K
  K'1 : 1 ≤ K'
  H1 : 1 ≤ H
  lam0 : 0 < lam
  lamk : 4 * k * lam ≤ η₁ * ε
  pp : p = 13 * k * ε
  g1 : 48 * k * (K' + 1) * p ≤ 1 / 4
  ξ0 : ∀ n, 0 ≤ ξ n
  ξ1 : ∀ n ≤ k, ξ n ≤ 1
  ξζ : ∀ n ≤ k, ξ n ≤ ζ / 80
  ξr : ∀ n' n, n' < n → ξ n' * (2 * K' + 1) + ε * (2 * (H * K') + 2)
    + p * 3 ^ k * (H * K' + 1) ≤ ξ n
  D1 : 1 ≤ D
  l0 : 0 ≤ l

namespace Cst
variable (a : Cst)

/-- `σ i = 1 - i / (2 T)` -/
def σ (i : ℕ) : ℝ := 1 - i * a.ε / 2

/-- upper bound for the weight of an alive label with the load `θ` -/
def kap (i : ℕ) (θ : ℝ) : ℝ := (a.σ i) ^ (-(θ + a.ζ)) / (2 * a.D)

/-- allowed error of the loads -/
def zz (i : ℕ) : ℝ := a.ζ / 20 * (1 + i * a.ε)

/-- allowed error of the test sums -/
def err (i : ℕ) : ℝ := a.lam * (1 + i * a.ε)

lemma ε1 : a.ε ≤ 1 / 1000 := by linarith [a.ζ1, a.εζ]
lemma p0 : 0 ≤ a.p := by rw [a.pp]; have := a.ε0; positivity
lemma iε {i : ℕ} (hi : i ≤ a.T) : 0 ≤ i * a.ε ∧ i * a.ε ≤ 1 := by
  have h : (i : ℝ) ≤ a.T := by exact_mod_cast hi
  exact ⟨mul_nonneg (Nat.cast_nonneg i) a.ε0.le,
    (mul_le_mul_of_nonneg_right h a.ε0.le).trans_eq a.hT⟩
lemma σ_ge {i : ℕ} (hi : i ≤ a.T) : 1 / 2 ≤ a.σ i := by unfold σ; linarith [(a.iε hi).2]
lemma σ_le {i : ℕ} (hi : i ≤ a.T) : a.σ i ≤ 1 := by unfold σ; linarith [(a.iε hi).1]
lemma σ_pos {i : ℕ} (hi : i ≤ a.T) : 0 < a.σ i := by linarith [a.σ_ge hi]
lemma σ_succ (i : ℕ) : a.σ (i + 1) = a.σ i - a.ε / 2 := by unfold σ; push_cast; ring
lemma err_bounds {i : ℕ} (hi : i ≤ a.T) : 0 < a.err i ∧ a.err i ≤ 2 * a.lam := by
  unfold err
  have := a.iε hi
  have := a.lam0
  constructor <;> nlinarith
lemma err_succ (i : ℕ) : a.err (i + 1) = a.err i + a.lam * a.ε := by unfold err; push_cast; ring
lemma lam_le : a.lam ≤ a.η₁ * a.ε / 4 := by
  have h1 : (1 : ℝ) ≤ a.k := by exact_mod_cast a.k1
  nlinarith [a.lamk, a.lam0]
lemma lam_le' : a.lam ≤ a.ε / 4 := by
  refine a.lam_le.trans ?_
  have := mul_le_mul_of_nonneg_right a.η1 a.ε0.le
  linarith

/-- relative error of the sums over the choices of a block -/
lemma delta {i n : ℕ} (hi : i ≤ a.T) (hn : n ≤ a.k) {m : ℝ} (hm : a.η₁ ≤ m) :
    (1 + a.err i) ^ n - 1 ≤ a.ε * m := by
  obtain ⟨e0, e1⟩ := a.err_bounds hi
  have hn' : (n : ℝ) ≤ a.k := by exact_mod_cast hn
  have h1 : (n : ℝ) * a.err i ≤ 2 * a.k * a.lam := by
    have := mul_le_mul hn' e1 e0.le (Nat.cast_nonneg _)
    linarith
  have h2 : 4 * a.k * a.lam ≤ a.ε := a.lamk.trans (by
    have := mul_le_mul_of_nonneg_right a.η1 a.ε0.le
    linarith)
  have x0 : 0 ≤ (n : ℝ) * a.err i := by positivity
  have x1 : (n : ℝ) * a.err i ≤ 1 := by linarith [a.ε1]
  have h3 : (1 + a.err i) ^ n ≤ Real.exp (n * a.err i) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (a.err i)]) n
  have h4 := exp_le_quad (y := (n : ℝ) * a.err i) (by rwa [abs_of_nonneg x0])
  have h5 : ((n : ℝ) * a.err i) ^ 2 ≤ n * a.err i := by nlinarith
  have h6 : a.η₁ * a.ε ≤ a.ε * m := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm a.ε0.le
  linarith [a.lamk]

lemma ε_le_ξ {n : ℕ} (hn : 0 < n) : a.ε ≤ a.ξ n := by
  refine le_trans ?_ (a.ξr 0 n hn)
  have h1 := a.ξ0 0
  have h2 := a.K'1
  have h3 := a.H1
  have h4 := a.p0
  have h5 := a.ε0
  have : 0 ≤ a.ε * (2 * (a.H * a.K') + 1) := by positivity
  have : 0 ≤ a.ξ 0 * (2 * a.K' + 1) := by positivity
  have : 0 ≤ a.p * 3 ^ a.k * (a.H * a.K' + 1) := by positivity
  linarith

lemma kap_nonneg {i : ℕ} (hi : i ≤ a.T) (θ : ℝ) : 0 ≤ a.kap i θ :=
  div_nonneg (Real.rpow_nonneg (a.σ_pos hi).le _) (by linarith [a.D1])

lemma kap_mono {i : ℕ} (hi : i ≤ a.T) {θ θ' : ℝ} (h : θ ≤ θ') : a.kap i θ ≤ a.kap i θ' :=
  div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge (a.σ_pos hi) (a.σ_le hi)
    (by linarith)) (by linarith [a.D1])

/-- `kap` changes at most by the factor 3 -/
lemma kap_T {i j : ℕ} (hi : i ≤ a.T) (hj : j ≤ a.T) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    a.kap j θ ≤ 3 * a.kap i θ := by
  unfold kap
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by linarith [a.D1])
  have x0 : 0 ≤ θ + a.ζ := by linarith [a.ζ0]
  have h2 : (a.σ j) ^ (-(θ + a.ζ)) ≤ 3 := by
    calc (a.σ j) ^ (-(θ + a.ζ)) ≤ (1 / 2 : ℝ) ^ (-(θ + a.ζ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (a.σ_ge hj) (by linarith)
      _ ≤ (1 / 2 : ℝ) ^ (-(3 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [a.ζ1])
      _ = 2 ^ (3 / 2 : ℝ) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      _ ≤ 3 := by
          have : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2)]
  have h3 : 1 ≤ (a.σ i) ^ (-(θ + a.ζ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (a.σ_pos hi) (a.σ_le hi) (by linarith)
  linarith

/-- The hit probability is at most the loss that `kap` allows. -/
lemma hit_bound {i : ℕ} (hi : i < a.T) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 + 2 * a.ε) * a.kap i 1 * ((θ + a.zz i) * (a.ε * a.D)) ≤ 2 * a.ε ∧
    (1 + 2 * a.ε) * a.kap i 1 * ((θ + a.zz i) * (a.ε * a.D))
      ≤ 1 - (a.σ (i + 1) / a.σ i) ^ (θ + a.ζ) := by
  have s0 := a.σ_pos hi.le
  have s1 := a.σ_ge hi.le
  have s2 := a.σ_le hi.le
  have hD : 0 < a.D := by linarith [a.D1]
  have e0 := a.ε0
  have e1 := a.ε1
  have z0 := a.ζ0
  have z1 := a.ζ1
  have ez := a.εζ
  obtain ⟨i0, i1⟩ := a.iε hi.le
  have zz1 : a.zz i ≤ a.ζ / 10 := by unfold zz; nlinarith
  have zz0 : 0 ≤ a.zz i := by unfold zz; positivity
  -- `σ^(-ζ) ≤ 1 + 3 ζ / 4`
  have b1 : (a.σ i) ^ (-a.ζ) ≤ 1 + 3 / 4 * a.ζ := by
    calc (a.σ i) ^ (-a.ζ) ≤ (1 / 2 : ℝ) ^ (-a.ζ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) s1 (by linarith)
      _ = Real.exp (Real.log 2 * a.ζ) := by
          rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]; ring_nf
      _ ≤ 1 + Real.log 2 * a.ζ + (Real.log 2 * a.ζ) ^ 2 := by
          have l0 := Real.log_two_gt_d9
          have l1 := Real.log_two_lt_d9
          refine exp_le_quad ?_
          rw [abs_of_nonneg (by positivity)]
          nlinarith
      _ ≤ _ := by
          have l0 := Real.log_two_gt_d9
          have l1 := Real.log_two_lt_d9
          have : Real.log 2 * a.ζ ≤ 0.6931471808 * a.ζ := mul_le_mul_of_nonneg_right l1.le z0.le
          have h2 : (Real.log 2 * a.ζ) ^ 2 ≤ (0.6931471808 * a.ζ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) this 2
          nlinarith
  have b0 : 0 ≤ (a.σ i) ^ (-a.ζ) := Real.rpow_nonneg s0.le _
  set x := a.ε / (2 * a.σ i) with hx
  have x0 : 0 < x := by positivity
  have x1 : x ≤ a.ε := by
    rw [hx, div_le_iff₀ (by positivity)]; nlinarith
  have e : (1 + 2 * a.ε) * a.kap i 1 * ((θ + a.zz i) * (a.ε * a.D))
      = (1 + 2 * a.ε) * (a.σ i) ^ (-a.ζ) * (θ + a.zz i) * x := by
    unfold kap
    rw [neg_add, Real.rpow_add s0, Real.rpow_neg_one, hx]
    field_simp
  have b2 : (1 + 2 * a.ε) * (a.σ i) ^ (-a.ζ) * (θ + a.zz i) ≤ (1 - a.ε) * (θ + a.ζ) := by
    have c1 : (1 + 2 * a.ε) * (a.σ i) ^ (-a.ζ) ≤ 1 + 4 / 5 * a.ζ := by
      have := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ 1 + 2 * a.ε)
      nlinarith
    have c2 : (1 + 2 * a.ε) * (a.σ i) ^ (-a.ζ) * (θ + a.zz i)
        ≤ (1 + 4 / 5 * a.ζ) * (θ + a.ζ / 10) := by
      refine mul_le_mul c1 (by linarith) (by positivity) (by positivity)
    nlinarith [mul_nonneg h0 z0.le, mul_nonneg z0.le (sub_nonneg.2 h1), mul_nonneg h0 e0.le]
  rw [e]
  constructor
  · have : (1 - a.ε) * (θ + a.ζ) ≤ 2 := by nlinarith
    have h3 := mul_le_mul (b2.trans this) x1 x0.le (by norm_num)
    linarith
  · have hr : a.σ (i + 1) / a.σ i = 1 - x := by
      rw [a.σ_succ, hx]; field_simp
    have q0 : 0 ≤ θ + a.ζ := by linarith
    have h3 : (1 - x) ^ (θ + a.ζ) ≤ Real.exp (-(x * (θ + a.ζ))) := by
      have : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      refine (Real.rpow_le_rpow (by linarith) this q0).trans_eq ?_
      rw [← Real.exp_mul]; ring_nf
    have h4 : Real.exp (-(x * (θ + a.ζ))) ≤ 1 - x * (θ + a.ζ) * (1 - a.ε) := by
      have y0 : 0 ≤ x * (θ + a.ζ) := by positivity
      have y1 : x * (θ + a.ζ) ≤ 2 * a.ε := by nlinarith
      -- `exp (-y) ≤ 1 / (1 + y)`
      have h5 : Real.exp (-(x * (θ + a.ζ))) ≤ 1 - x * (θ + a.ζ) + (x * (θ + a.ζ)) ^ 2 / 2 := by
        have h6 := Real.quadratic_le_exp_of_nonneg y0
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by nlinarith)]
        refine le_trans ?_ h6
        rw [inv_le_iff_one_le_mul₀ (by nlinarith)]
        set y := x * (θ + a.ζ)
        have : (1 + y + y ^ 2 / 2) * (1 - y + y ^ 2 / 2) = 1 + y ^ 4 / 4 := by ring
        rw [this]; nlinarith [sq_nonneg (y ^ 2)]
      nlinarith
    rw [hr]
    have := mul_le_mul_of_nonneg_right b2 x0.le
    linarith

end Cst
end
end Thick

import Small
import Riem
import ParamS

/-!
# Data and numbers together

`Inp` is a system of blocks with densities `F v`. `dat_ex` splits the densities and defines the
functions `h_T` of (6). `big` is the law for large `d`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
attribute [-instance] instDecidableEqProd

variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J]

/-- the bound for the mean loss -/
def Wz (ζ θ : ℝ) : ℝ := 2 ^ ζ * Wt θ

/-- the halving for given data -/
def mkHS (P : Dat R V L J)
    (h : HN P.a.k (Fintype.card (Option (Bool × J))) (P.a.K * P.a.H) P.a.D) :
    HS R V L (Option (Bool × J)) :=
  { h with
    β := P.β
    X := fun p q => P.X p.1 p.2 q.1 q.2
    symm := fun p q => P.symm _ _ _ _
    S := P.S
    θ := fun p => P.θ p.1 p.2
    μ := P.tests
    i₀ := .none
    k := P.a.k
    U := P.a.K * P.a.H
    D := P.a.D
    θ0 := fun p => P.θ0 _ _
    θ1 := fun p => P.θ1 _ _
    μ0 := fun v i y => by
      rcases i with _ | ⟨b, j⟩
      · exact zero_le_one
      · exact mul_nonneg (P.f0 _ _ _) (P.h0 _ _ _)
    μU := fun v i y => by
      have k := P.a.K1
      have h := P.a.H1
      rcases i with _ | ⟨b, j⟩
      · exact (one_le_mul_of_one_le_of_one_le k h : (1 : ℝ) ≤ _)
      · exact mul_le_mul (P.fK b v y) (P.hH v j y) (P.h0 v j y) (by linarith)
    μ1 := fun v => rfl
    size := P.size }

/-- **The law for large `d`.** -/
theorem Dat.big (P : Dat R V L J) (C : P.a.Rare (Fintype.card J))
    (h : HN P.a.k (Fintype.card (Option (Bool × J))) (P.a.K * P.a.H) P.a.D) (N : ℕ) {d : ℝ}
    (lam : h.e 0 ≤ P.a.lam) (l : h.δ * P.a.D + h.g 0 ≤ P.a.l) (hζ : h.g 0 ≤ P.a.ζ / 200 * P.a.D)
    (hd : d = P.a.D * 2 ^ N) (α : ∀ r t, P.S.α r t = 1 / (2 * d))
    (tot : ∀ r t, ((univ.filter fun q : R × L => P.X r t q.1 q.2).card : ℝ) ≤ P.θ r t * d)
    (deg : ∀ r t r', ((univ.filter fun q : R × L => P.X r t q.1 q.2 ∧ q.1 = r').card : ℝ)
      ≤ h.δ * d) (hγ : 0 ≤ P.gm) :
    ∃ Λ, P.FinalLaw (Wz P.a.ζ) (P.Gm C) P.gm h.η Λ := by
  have F : P.Fits (mkHS P h) N d := by
    refine ⟨rfl, fun p q => Iff.rfl, rfl, fun r t => rfl, rfl, rfl, rfl, h.e0, h.g0, lam, l, hζ, hd,
      α, tot, deg⟩
  exact F.final C (fun θ h0 h1 => P.a.riemann h0 h1) hγ

/-- a system of blocks, and densities -/
structure Inp (k : ℕ) (M₁ η₀ δ : ℝ) (R V L : Type*) [Fintype R] [Fintype L] extends Net R V L where
  S : Sys R L
  d : ℝ
  d0 : 0 < d
  θ : R → L → ℝ
  F : V → (R → L) → ℝ
  hα : ∀ r t, S.α r t = 1 / (2 * d)
  θ0 : ∀ r t, 0 ≤ θ r t
  θ1 : ∀ r t, θ r t ≤ 1
  size : ∀ v, (univ.filter fun r => β r = v).card ≤ k
  tot : ∀ r t, ((univ.filter fun q : R × L => X r t q.1 q.2).card : ℝ) ≤ θ r t * d
  deg : ∀ r t r', ((univ.filter fun q : R × L => X r t q.1 q.2 ∧ q.1 = r').card : ℝ) ≤ δ * d
  F0 : ∀ v y, 0 ≤ F v y
  FM : ∀ v y, F v y ≤ M₁
  F1 : ∀ v, S.E (F v) = 1
  Fη : ∀ v y, F v y = 0 ∨ η₀ ≤ F v y
  Fd : ∀ v, Dep (univ.filter fun r => β r = v) (F v)
  marg : ∀ v r, β r = v → ∀ z, S.M {r} (F v) z ≤ 1 + 1 / (80000 * k)
  en : ∀ v, ∀ T ⊆ univ.filter (fun r => β r = v), T.Nonempty →
    (1 / 2) ^ T.card * S.E (fun y => S.M T (F v) y ^ 2 * ∏ r ∈ T, Wt (θ r (y r))) ≤ 7 / 10

lemma Wt_bounds {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : 1 ≤ Wt θ ∧ Wt θ ≤ 1387 / 1000 := by
  unfold Wt
  constructor <;> nlinarith

lemma two_ζ {k : ℕ} (k1 : 1 ≤ k) {n : ℕ} (hn : n ≤ k) :
    1 ≤ ((2 : ℝ) ^ (1 / (1000 * k) : ℝ)) ^ n ∧
      ((2 : ℝ) ^ (1 / (1000 * k) : ℝ)) ^ n ≤ 10011 / 10000 := by
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have k0 : (0 : ℝ) < k := by linarith
  have hn' : (n : ℝ) ≤ k := by exact_mod_cast hn
  constructor
  · exact one_le_pow₀ (Real.one_le_rpow one_le_two (by positivity))
  · rw [Real.rpow_def_of_pos two_pos, ← Real.exp_nat_mul]
    have l2 := Real.log_two_lt_d9
    have l1 := Real.log_two_gt_d9
    have h1 : (n : ℝ) * (Real.log 2 * (1 / (1000 * k))) ≤ 1 / 1000 := by
      have e : (n : ℝ) * (Real.log 2 * (1 / (1000 * k))) = n / k * (Real.log 2 / 1000) := by
        field_simp
      rw [e]
      have : (n : ℝ) / k ≤ 1 := by rw [div_le_one k0]; exact hn'
      have := mul_le_mul this (by linarith : Real.log 2 / 1000 ≤ 1 / 1000) (by linarith) zero_le_one
      linarith
    refine (Real.exp_le_exp.2 h1).trans ((exp_le_quad (by rw [abs_of_nonneg] <;> norm_num)).trans
      (by norm_num))

lemma Wz_bounds {k : ℕ} (k1 : 1 ≤ k) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    1 ≤ Wz (1 / (1000 * k)) θ ∧ Wz (1 / (1000 * k)) θ ≤ 2 := by
  have h2 := two_ζ k1 k1
  rw [pow_one] at h2
  have h3 := Wt_bounds h0 h1
  unfold Wz
  constructor
  · exact one_le_mul_of_one_le_of_one_le h2.1 h3.1
  · have := mul_le_mul h2.2 h3.2 (by linarith) (by norm_num)
    linarith

/-- **The data for the process.** -/
theorem dat_ex {k : ℕ} {M₁ η₀ δ η : ℝ} (k1 : 1 ≤ k) (M1 : 1 ≤ M₁) (η00 : 0 < η₀) (η01 : η₀ ≤ 1)
    (η0 : 0 < η) (hη : 2 ^ (k + 1) * η ≤ 1 / 2) (I : Inp k M₁ η₀ δ R V L) (a : Cst)
    (hk : a.k = k) (hK : a.K = M₁ / η) (hH : a.H = 2 ^ k * (M₁ + 1)) (h1 : a.η₁ = η)
    (h2 : a.η₂ = η * η₀) (hζ : a.ζ = 1 / (1000 * k)) :
    ∃ P : Dat R V L (Finset (Fin k)), P.a = a ∧ P.toNet = I.toNet ∧ P.S = I.S ∧ P.θ = I.θ ∧
      (∀ v y, P.ν v y = I.F v y) ∧ (∀ v, P.pm false v ≤ 2 ^ (k + 1) * η) ∧
      ∀ v, ∀ T ⊆ P.Bl v, T.Nonempty → ∃ j, ∀ y,
        P.h v j y = (1 / 2) ^ T.card * P.hh (Wz a.ζ) v P.j₀ T y := by
  have αp : ∀ r t, 0 < I.S.α r t := fun r t => by
    rw [I.hα]; have := I.d0; positivity
  have hs := fun v => I.S.split αp (I.size v) (I.F0 v) (I.FM v) (I.F1 v) (I.Fη v) (I.Fd v) M1 η00
    η01 η0 hη
  choose f p p0 p1 f0 fK f1 fη fd fs fF p2 using hs
  -- numbers of the rows in a block
  have hidx : ∃ idx : R → Fin k, ∀ r r', I.β r = I.β r' → idx r = idx r' → r = r' := by
    have : ∀ v, ∃ e : (univ.filter fun r => I.β r = v) → Fin k, Injective e := fun v => by
      have h : Fintype.card (univ.filter fun r => I.β r = v) ≤ Fintype.card (Fin k) := by
        rw [Fintype.card_coe, Fintype.card_fin]; exact I.size v
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
      exact ⟨e, e.injective⟩
    choose e he using this
    refine ⟨fun r => e (I.β r) ⟨r, mem_filter.2 ⟨mem_univ _, rfl⟩⟩, fun r r' h h' => ?_⟩
    have key : ∀ v (h1 : I.β r = v), e (I.β r) ⟨r, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
        = e v ⟨r, mem_filter.2 ⟨mem_univ _, h1⟩⟩ := fun v h1 => by subst h1; rfl
    beta_reduce at h'
    rw [key _ h] at h'
    exact congrArg Subtype.val (he _ h')
  obtain ⟨idx, hidx⟩ := hidx
  let ξ : V → ℝ := fun v => a.ξ (univ.filter fun r => I.β r = v).card
  have ξ0 : ∀ v, 0 ≤ ξ v := fun v => a.ξ0 _
  have ξ1 : ∀ v, ξ v ≤ 1 := fun v => a.ξ1 _ (hk ▸ I.size v)
  let raw : V → Finset R → (R → L) → ℝ := fun v T y => (1 / 2) ^ T.card *
    (p v true * (I.S.M T (f v true) y + ξ v) * ∏ r ∈ T, Wz a.ζ (I.θ r (y r))
      + p v false * (I.S.M T (f v false) y + ξ v) * 3 ^ T.card)
  let TT : V → Finset (Fin k) → Finset R := fun v j =>
    (univ.filter fun r => I.β r = v).filter fun r => idx r ∈ j
  have hW : ∀ r t, 1 ≤ Wz a.ζ (I.θ r t) ∧ Wz a.ζ (I.θ r t) ≤ 2 := fun r t => by
    rw [hζ]; exact Wz_bounds k1 (I.θ0 r t) (I.θ1 r t)
  have A0 : ∀ v b T y, 0 ≤ I.S.M T (f v b) y + ξ v := fun v b T y =>
    add_nonneg (I.S.M_nonneg (f0 v b) _ _) (ξ0 v)
  have raw0 : ∀ v T y, 0 ≤ raw v T y := fun v T y => mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (mul_nonneg (p0 v _) (A0 _ _ _ _)) (prod_nonneg fun r _ => by
      linarith [(hW r (y r)).1])) (mul_nonneg (mul_nonneg (p0 v _) (A0 _ _ _ _)) (by positivity)))
  have hM : ∀ v T y, p v true * I.S.M T (f v true) y + p v false * I.S.M T (f v false) y ≤ M₁ :=
    fun v T y => by
      have e : p v true * I.S.M T (f v true) y + p v false * I.S.M T (f v false) y
          = I.S.M T (I.F v) y := by
        unfold M
        rw [← I.S.E_smul, ← I.S.E_smul, ← I.S.E_add]
        congr 1; funext z; exact fF v _
      rw [e]; exact I.S.E_le_of fun z => I.FM v _
  have M0 : 0 ≤ M₁ := by linarith
  have rawH : ∀ v T y, T.card ≤ k → raw v T y ≤ 2 ^ k * (M₁ + 1) := fun v T y hT => by
    have b1 : ∏ r ∈ T, Wz a.ζ (I.θ r (y r)) ≤ 3 ^ T.card := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun r _ => by linarith [(hW r (y r)).1]) fun r _ => by
        linarith [(hW r (y r)).2]
    have b2 := mul_le_mul_of_nonneg_left b1 (mul_nonneg (p0 v true) (A0 v true T y))
    have b3 : p v true * (I.S.M T (f v true) y + ξ v) + p v false * (I.S.M T (f v false) y + ξ v)
        ≤ M₁ + 1 := by
      have := hM v T y
      have h3 : (p v true + p v false) * ξ v ≤ 1 := by rw [p1, one_mul]; exact ξ1 v
      linarith
    have b4 := mul_le_mul_of_nonneg_right b3 (by positivity : (0 : ℝ) ≤ 3 ^ T.card)
    have b5 : (1 / 2 : ℝ) ^ T.card * 3 ^ T.card ≤ 2 ^ k := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans
        (pow_le_pow_right₀ one_le_two hT)
    calc raw v T y ≤ (1 / 2) ^ T.card * ((M₁ + 1) * 3 ^ T.card) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 / 2 : ℝ) ^ T.card * 3 ^ T.card * (M₁ + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b5 (by linarith)
  have H1 : (1 : ℝ) ≤ 2 ^ k * (M₁ + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (by linarith)
  let P : Dat R V L (Finset (Fin k)) :=
    { I.toNet with
      a := a
      S := I.S
      θ := I.θ
      h := fun v j => if j = ∅ then fun _ => 1 else raw v (TT v j)
      j₀ := ∅
      f := fun b v => f v b
      pm := fun b v => p v b
      pm0 := fun b v => p0 v b
      pm1 := p1
      f0 := fun b v => f0 v b
      fK := fun b v y => (fK v b y).trans hK.ge
      f1 := fun b v => f1 v b
      fη := fun b v y => (fη v b y).imp id fun h => h2.le.trans h
      fd := fun b v => fd v b
      αp := αp
      h0 := fun v j y => by
        by_cases hj : j = ∅
        · simp only [ite_eq_left hj]; exact zero_le_one
        · simp only [ite_eq_right hj]; exact raw0 _ _ _
      hH := fun v j y => by
        rw [hH]
        by_cases hj : j = ∅
        · simp only [ite_eq_left hj]; exact H1
        · simp only [ite_eq_right hj]
          exact rawH _ _ _ ((card_le_card (filter_subset _ _)).trans (I.size v))
      hd := fun v j => by
        by_cases hj : j = ∅
        · simp only [ite_eq_left hj]; exact dep_const _ _
        · simp only [ite_eq_right hj]
          intro y y' h
          have h' : ∀ r ∈ TT v j, y r = y' r := fun r hr => h r (mem_filter.1 hr).1
          simp only [raw]
          rw [I.S.M_congr _ _ h', I.S.M_congr _ (f v false) h',
            prod_congr rfl fun r hr => by rw [h' r hr]]
      hj := fun v => ite_eq_left rfl
      θ0 := I.θ0
      θ1 := I.θ1
      size := fun v => hk ▸ I.size v
      split := fun v B hB z => (fs v B hB z).imp id fun h => h1.le.trans h
      marg := fun v r hr z => by
        have e : p v true * I.S.M {r} (f v true) z + p v false * I.S.M {r} (f v false) z
            = I.S.M {r} (I.F v) z := by
          unfold M
          rw [← I.S.E_smul, ← I.S.E_smul, ← I.S.E_add]
          congr 1; funext z; exact fF v _
        rw [e]
        refine (I.marg v r hr z).trans (le_of_eq ?_)
        rw [hζ, div_div]; congr 2; ring
      νη := fun v y => by
        rw [fF]
        refine (I.Fη v y).imp id fun h => le_trans ?_ h
        rw [h2]
        have : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ one_le_two
        exact mul_le_of_le_one_left η00.le (by nlinarith) }
  refine ⟨P, rfl, rfl, rfl, rfl, fun v y => fF v y, p2, fun v T hT hne => ⟨T.image idx, fun y => ?_⟩⟩
  have hj : T.image idx ≠ ∅ := (hne.image idx).ne_empty
  have hTT : TT v (T.image idx) = T := by
    ext r
    simp only [TT, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨h3, r', h4, h5⟩
      have h6 := (mem_filter.1 (hT h4)).2
      rw [← hidx r' r (h6.trans h3.symm) h5]; exact h4
    · intro h
      exact ⟨(mem_filter.1 (hT h)).2, r, h, rfl⟩
  have e1 : P.h v (T.image idx) y = raw v T y := by
    change (if T.image idx = ∅ then fun _ => 1 else raw v (TT v (T.image idx))) y = _
    rw [ite_eq_right hj, hTT]
  have e2 : ∀ b, (fun y => P.f b v y * P.h v P.j₀ y) = f v b := fun b => by
    funext y; rw [P.hj]; exact mul_one _
  rw [e1]
  unfold Dat.hh
  rw [e2, e2]
  rfl

end
end Thick

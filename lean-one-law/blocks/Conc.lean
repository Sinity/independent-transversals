import Prob

/-!
# Exponential inequalities

`E_seq`: products of factors that are revealed one after the other. `tail_seq`: an upper tail for a sum
of nonnegative terms, each of them small and with a bounded mean given the earlier variables.
`conc`: two-sided concentration for the total weight of the points that are not hit
(Lemma 7.8 of the paper, with a slightly larger constant).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function
open scoped Classical
noncomputable section

lemma exp_le_quad {y : ℝ} (h : |y| ≤ 1) : Real.exp y ≤ 1 + y + y ^ 2 := by
  have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h)).2
  linarith

namespace Sys
variable {I L : Type*} [Fintype I] [Fintype L] (S : Sys I L)

/-- the variables up to `v` in the order given by `rk` -/
def upto (rk : I → ℕ) (v : I) : Finset I := univ.filter fun u => rk u ≤ rk v

lemma E_seq (rk : I → ℕ) (inj : Injective rk) {F : I → (I → L) → ℝ} (F0 : ∀ v z, 0 ≤ F v z)
    (dep : ∀ v, Dep (upto rk v) (F v)) {b : I → ℝ} (mean : ∀ v z, S.Av v (F v) z ≤ b v)
    (s : Finset I) (hL : Nonempty (I → L)) :
    S.E (fun z => ∏ v ∈ s, F v z) ≤ ∏ v ∈ s, b v := by
  have b0 : ∀ v, 0 ≤ b v := fun v =>
    (S.Av_nonneg (F0 v) (Classical.choice hL)).trans (mean v _)
  induction s using Finset.induction_on_max_value rk with
  | empty => simp only [prod_empty]; exact (S.E_const 1).le
  | insert a s ha hmax ih =>
    have d : Dep (univ.filter fun u => rk u < rk a) fun z => ∏ v ∈ s, F v z := by
      refine Dep.prod s fun v hv => (dep v).mono fun u hu => ?_
      have h1 := (mem_filter.1 hu).2
      have h2 : rk v ≠ rk a := fun h => ha (inj h ▸ hv)
      exact mem_filter.2 ⟨mem_univ _, lt_of_le_of_lt h1 (lt_of_le_of_ne (hmax v hv) h2)⟩
    have e : S.E (fun z => ∏ v ∈ insert a s, F v z)
        = S.E fun z => (∏ v ∈ s, F v z) * S.Av a (F a) z := by
      rw [← S.E_Av a]
      congr 1; funext z
      rw [← S.Av_mul (i := a) (by simp) d (F a) z]
      unfold Av
      refine sum_congr rfl fun x _ => ?_
      beta_reduce
      rw [prod_insert ha]; ring
    rw [e, prod_insert ha, mul_comm (b a)]
    refine (S.E_mono fun z => mul_le_mul_of_nonneg_left (mean a z)
      (prod_nonneg fun v _ => F0 v z)).trans ?_
    rw [S.E_mul_const]
    exact mul_le_mul_of_nonneg_right ih (b0 a)

lemma tail_seq (rk : I → ℕ) (inj : Injective rk) (hL : Nonempty (I → L))
    {G : I → (I → L) → ℝ} {s t u : ℝ} (G0 : ∀ v z, 0 ≤ G v z) (Gs : ∀ v z, G v z ≤ s)
    (dep : ∀ v, Dep (upto rk v) (G v)) {g : I → ℝ} (mean : ∀ v z, S.Av v (G v) z ≤ g v)
    (t0 : 0 ≤ t) (ts : t * s ≤ 1) :
    S.Pr (fun z => ∑ v, g v + u < ∑ v, G v z) ≤ Real.exp (t ^ 2 * s * ∑ v, g v - t * u) := by
  have key : S.E (fun z => Real.exp (t * ∑ v, G v z))
      ≤ Real.exp ((t + t ^ 2 * s) * ∑ v, g v) := by
    have h := S.E_seq rk inj (F := fun v z => Real.exp (t * G v z))
      (b := fun v => Real.exp ((t + t ^ 2 * s) * g v)) (fun _ _ => (Real.exp_pos _).le)
      (fun v => (dep v).comp fun y => Real.exp (t * y)) (fun v z => ?_) univ hL
    · simpa only [← Real.exp_sum, ← mul_sum] using h
    · have g0 : 0 ≤ g v := (S.Av_nonneg (G0 v) z).trans (mean v z)
      have s0 : 0 ≤ s := (G0 v z).trans (Gs v z)
      have h1 : ∀ z, Real.exp (t * G v z) ≤ 1 + (t + t ^ 2 * s) * G v z := fun z => by
        have a0 := mul_nonneg t0 (G0 v z)
        have a1 := (mul_le_mul_of_nonneg_left (Gs v z) t0).trans ts
        have h := exp_le_quad (y := t * G v z) (by rw [abs_of_nonneg a0]; exact a1)
        have h2 := mul_le_mul_of_nonneg_left (Gs v z) (mul_nonneg (sq_nonneg t) (G0 v z))
        nlinarith
      calc S.Av v (fun z => Real.exp (t * G v z)) z
          ≤ S.Av v (fun z => 1 + (t + t ^ 2 * s) * G v z) z := S.Av_mono h1 z
        _ = 1 + (t + t ^ 2 * s) * S.Av v (G v) z := by
            unfold Av
            simp only [mul_add, mul_one, sum_add_distrib, S.α1, mul_sum]
            congr 1
            exact sum_congr rfl fun x _ => by ring
        _ ≤ 1 + (t + t ^ 2 * s) * g v := by
            have := mul_le_mul_of_nonneg_left (mean v z) (by positivity : 0 ≤ t + t ^ 2 * s)
            linarith
        _ ≤ _ := by linarith [Real.add_one_le_exp ((t + t ^ 2 * s) * g v)]
  refine (S.Pr_markov t0 key (u := ∑ v, g v + u)).trans_eq ?_
  congr 1; ring

/-! ### Points that are not hit -/

variable {Z : Type*} [Fintype Z] (hit : I → L → Z → Prop)

/-- probability that the variable `v` hits `z` -/
def ph (v : I) (z : Z) : ℝ := ∑ x, S.α v x * ind (hit v x z)

lemma ph_nonneg (v : I) (z : Z) : 0 ≤ S.ph hit v z :=
  sum_nonneg fun x _ => mul_nonneg (S.α0 v x) (ind_nonneg _)

lemma ph_le_one (v : I) (z : Z) : S.ph hit v z ≤ 1 := by
  rw [← S.α1 v]
  exact sum_le_sum fun x _ => mul_le_of_le_one_right (S.α0 v x) (ind_le_one _)

/-- probability that `z` is not hit -/
def pn (z : Z) : ℝ := ∏ v, (1 - S.ph hit v z)

/-- `z` is not hit -/
def nh (x : I → L) (z : Z) : ℝ := ∏ v, (1 - ind (hit v (x v) z))

omit [Fintype L] [Fintype Z] in
lemma nh_eq (x : I → L) (z : Z) : nh hit x z = ind (∀ v, ¬ hit v (x v) z) := by
  unfold nh
  by_cases h : ∀ v, ¬ hit v (x v) z
  · rw [ind_true h]
    exact prod_eq_one fun v _ => by rw [ind_false (h v)]; norm_num
  · rw [ind_false h]
    push Not at h
    obtain ⟨v, hv⟩ := h
    exact prod_eq_zero (mem_univ v) (by rw [ind_true hv]; norm_num)

/-- some variables are revealed -/
private def mix (A : Finset I) (x : I → L) (z : Z) : ℝ :=
  ∏ v, if v ∈ A then 1 - ind (hit v (x v) z) else 1 - S.ph hit v z

lemma conc_exp {g : Z → ℝ} (g0 : ∀ z, 0 ≤ g z) {s τ : ℝ} (s0 : 0 ≤ s)
    (hs : ∀ v x, ∑ z, g z * ind (hit v x z) ≤ s) (ts : |τ| * s ≤ 1) (A : Finset I) :
    S.E (fun x => Real.exp (τ * (∑ z, g z * S.mix hit A x z - ∑ z, g z * S.pn hit z)))
      ≤ Real.exp (τ ^ 2 * s * ∑ v ∈ A, ∑ z, g z * S.ph hit v z) := by
  induction A using Finset.induction_on with
  | empty =>
    have : ∀ x z, S.mix hit ∅ x z = S.pn hit z := fun x z => by simp [mix, pn]
    simp [this, S.E_const]
  | @insert a A ha ih =>
    -- the common factor
    let R : (I → L) → Z → ℝ := fun x z =>
      ∏ v ∈ univ.erase a, if v ∈ A then 1 - ind (hit v (x v) z) else 1 - S.ph hit v z
    have R0 : ∀ x z, 0 ≤ R x z := fun x z => prod_nonneg fun v _ => by
      split_ifs
      · linarith [ind_le_one (hit v (x v) z)]
      · linarith [S.ph_le_one hit v z]
    have R1 : ∀ x z, R x z ≤ 1 := fun x z => prod_le_one₀ (fun v _ => by
      split_ifs
      · linarith [ind_le_one (hit v (x v) z)]
      · linarith [S.ph_le_one hit v z]) fun v _ => by
      split_ifs
      · linarith [ind_nonneg (hit v (x v) z)]
      · linarith [S.ph_nonneg hit v z]
    have Rd : ∀ (x : I → L) y z, R (update x a y) z = R x z := fun x y z =>
      prod_congr rfl fun v hv => by rw [update_of_ne (ne_of_mem_erase hv)]
    have m1 : ∀ x z, S.mix hit A x z = (1 - S.ph hit a z) * R x z := fun x z => by
      unfold mix
      rw [← mul_prod_erase univ _ (mem_univ a), ite_eq_right ha]
    have m2 : ∀ x z, S.mix hit (insert a A) x z = (1 - ind (hit a (x a) z)) * R x z := by
      intro x z
      unfold mix
      rw [← mul_prod_erase univ _ (mem_univ a), ite_eq_left (mem_insert_self a A)]
      congr 1
      refine prod_congr rfl fun v hv => ?_
      have : v ∈ insert a A ↔ v ∈ A := by simp [ne_of_mem_erase hv]
      simp only [this]
    let W : (I → L) → L → ℝ := fun x y => ∑ z, g z * R x z * ind (hit a y z)
    have W0 : ∀ x y, 0 ≤ W x y := fun x y =>
      sum_nonneg fun z _ => mul_nonneg (mul_nonneg (g0 z) (R0 x z)) (ind_nonneg _)
    have Ws : ∀ x y, W x y ≤ s := fun x y => (sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (g0 z) (R1 x z)) (ind_nonneg _)).trans
        (hs a y)
    let w : (I → L) → ℝ := fun x => ∑ y, S.α a y * W x y
    have w_eq : ∀ x, w x = ∑ z, g z * R x z * S.ph hit a z := fun x => by
      change ∑ y, S.α a y * ∑ z, g z * R x z * ind (hit a y z) = _
      simp only [mul_sum, ph]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
    have w0 : ∀ x, 0 ≤ w x := fun x => sum_nonneg fun y _ => mul_nonneg (S.α0 a y) (W0 x y)
    have ws : ∀ x, w x ≤ s := fun x => by
      calc w x ≤ ∑ y, S.α a y * s :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (Ws x y) (S.α0 a y)
        _ = s := by rw [← sum_mul, S.α1, one_mul]
    have wm : ∀ x, w x ≤ ∑ z, g z * S.ph hit a z := fun x => by
      rw [w_eq]
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (g0 z) (R1 x z)) (S.ph_nonneg hit a z)
    have diff : ∀ x, ∑ z, g z * S.mix hit (insert a A) x z - ∑ z, g z * S.pn hit z
        = (∑ z, g z * S.mix hit A x z - ∑ z, g z * S.pn hit z) + (w x - W x (x a)) := by
      intro x
      have : ∑ z, g z * S.mix hit (insert a A) x z
          = ∑ z, g z * S.mix hit A x z + (w x - W x (x a)) := by
        rw [w_eq, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun z _ => ?_
        rw [m1, m2]; ring
      rw [this]; ring
    -- one variable
    have one : ∀ x, S.Av a (fun x => Real.exp (τ * (w x - W x (x a)))) x
        ≤ Real.exp (τ ^ 2 * s * ∑ z, g z * S.ph hit a z) := by
      intro x
      have wd : ∀ y, w (update x a y) = w x := fun y => by simp only [w_eq, Rd]
      have Wd : ∀ y, W (update x a y) ((update x a y) a) = W x y := fun y => by
        rw [update_self]
        exact sum_congr rfl fun z _ => by rw [Rd]
      unfold Av
      simp only [wd, Wd]
      have h1 : ∀ y, Real.exp (τ * (w x - W x y))
          ≤ 1 + τ * (w x - W x y) + τ ^ 2 * (w x - W x y) ^ 2 := fun y => by
        have hh : |τ * (w x - W x y)| ≤ 1 := by
          rw [abs_mul]
          refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg τ)) ts
          rw [abs_le]
          constructor <;> linarith [W0 x y, Ws x y, w0 x, ws x]
        calc _ ≤ _ := exp_le_quad hh
          _ = _ := by ring
      have h2 : ∑ y, S.α a y * (1 + τ * (w x - W x y) + τ ^ 2 * (w x - W x y) ^ 2)
          = 1 + τ ^ 2 * (∑ y, S.α a y * W x y ^ 2 - w x ^ 2) := by
        have e1 : ∀ y, S.α a y * (1 + τ * (w x - W x y) + τ ^ 2 * (w x - W x y) ^ 2)
            = S.α a y * (1 + τ * w x + τ ^ 2 * w x ^ 2)
              - S.α a y * W x y * (τ + 2 * τ ^ 2 * w x)
              + τ ^ 2 * (S.α a y * W x y ^ 2) := fun y => by ring
        simp only [e1, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, S.α1]
        change 1 * (1 + τ * w x + τ ^ 2 * w x ^ 2) - w x * (τ + 2 * τ ^ 2 * w x) + _ = _
        ring
      have h3 : ∑ y, S.α a y * W x y ^ 2 ≤ s * w x := by
        rw [mul_sum]
        refine sum_le_sum fun y _ => ?_
        have := mul_le_mul_of_nonneg_left (Ws x y) (mul_nonneg (S.α0 a y) (W0 x y))
        nlinarith
      have h4 : τ ^ 2 * (∑ y, S.α a y * W x y ^ 2 - w x ^ 2)
          ≤ τ ^ 2 * s * ∑ z, g z * S.ph hit a z := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg τ)
        have := mul_le_mul_of_nonneg_left (wm x) s0
        nlinarith [sq_nonneg (w x)]
      calc _ ≤ ∑ y, S.α a y * (1 + τ * (w x - W x y) + τ ^ 2 * (w x - W x y) ^ 2) :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y) (S.α0 a y)
        _ ≤ 1 + τ ^ 2 * s * ∑ z, g z * S.ph hit a z := by rw [h2]; linarith
        _ ≤ _ := by linarith [Real.add_one_le_exp (τ ^ 2 * s * ∑ z, g z * S.ph hit a z)]
    have dA : Dep (univ.erase a) fun x =>
        Real.exp (τ * (∑ z, g z * S.mix hit A x z - ∑ z, g z * S.pn hit z)) := by
      intro x x' h
      have : ∀ z, S.mix hit A x z = S.mix hit A x' z := fun z => by
        rw [m1, m1]
        congr 1
        exact prod_congr rfl fun v hv => by rw [h v hv]
      simp only [this]
    simp only [diff, mul_add, Real.exp_add]
    rw [← S.E_Av a]
    have e : ∀ x, S.Av a (fun x => Real.exp (τ * (∑ z, g z * S.mix hit A x z
          - ∑ z, g z * S.pn hit z)) * Real.exp (τ * (w x - W x (x a)))) x
        = Real.exp (τ * (∑ z, g z * S.mix hit A x z - ∑ z, g z * S.pn hit z))
          * S.Av a (fun x => Real.exp (τ * (w x - W x (x a)))) x := fun x =>
      S.Av_mul (by simp) dA _ x
    refine (congrArg S.E (funext e)).trans_le ?_
    refine (S.E_mono fun x => mul_le_mul_of_nonneg_left (one x) (Real.exp_pos _).le).trans ?_
    rw [S.E_mul_const, sum_insert ha, mul_add, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le

/-- **Concentration for the points that are not hit.** `s` bounds the weight that one variable can
hit, `V` bounds `∑_v ∑_z g(z) P(v hits z)`. -/
theorem conc {g : Z → ℝ} (g0 : ∀ z, 0 ≤ g z) {s t V u : ℝ} (s0 : 0 ≤ s) (t0 : 0 ≤ t)
    (hs : ∀ v x, ∑ z, g z * ind (hit v x z) ≤ s) (ts : t * s ≤ 1)
    (hV : ∑ v, ∑ z, g z * S.ph hit v z ≤ V) :
    S.Pr (fun x => u < |∑ z, g z * nh hit x z - ∑ z, g z * S.pn hit z|)
      ≤ 2 * Real.exp (t ^ 2 * s * V - t * u) := by
  have e : ∀ x z, S.mix hit univ x z = nh hit x z := fun x z => by simp [mix, nh]
  have V0 : t ^ 2 * s * ∑ v, ∑ z, g z * S.ph hit v z ≤ t ^ 2 * s * V :=
    mul_le_mul_of_nonneg_left hV (by positivity)
  have h1 := S.conc_exp hit g0 s0 hs (τ := t) (by rwa [abs_of_nonneg t0]) univ
  have h2 := S.conc_exp hit g0 s0 hs (τ := -t) (by rwa [abs_neg, abs_of_nonneg t0]) univ
  simp only [e] at h1 h2
  rw [neg_sq] at h2
  simp only [neg_mul, ← mul_neg] at h2
  have p1 := S.Pr_markov t0 (u := u) (h1.trans (Real.exp_le_exp.2 V0))
  have p2 := S.Pr_markov t0 (u := u) (h2.trans (Real.exp_le_exp.2 V0))
  refine (S.Pr_mono (B' := fun x => u < ∑ z, g z * nh hit x z - ∑ z, g z * S.pn hit z ∨
    u < -(∑ z, g z * nh hit x z - ∑ z, g z * S.pn hit z)) fun x hx => lt_abs.1 hx).trans
    ((S.Pr_or _ _).trans ?_)
  linarith

end Sys
end
end Thick

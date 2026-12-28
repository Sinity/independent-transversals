import TypesB

/-!
# Given the lists

The law of the final word when the lists of alive labels are given: random types, then the rounds.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
namespace Dat
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] {P : Dat R V L J}

variable (P) in
/-- loss factor for one block -/
def Gm (P : Dat R V L J) (C : P.a.Rare (Fintype.card J)) : ℝ :=
  C.Q ^ (P.a.T + 1) * Real.exp (48 * P.a.k * (P.a.K' + 1) * P.a.p)

variable (P) in
/-- loss factor of the lower bound -/
def gm (P : Dat R V L J) : ℝ :=
  (1 - P.a.ε) * ((1 - 4 * P.a.k * P.a.ε) ^ P.a.k * (1 - 10 * P.a.k ^ 2 * P.a.ε ^ 2) ^ P.a.T)

lemma kε1 : 13 * (P.a.k * P.a.ε) ≤ 1 := by
  have h1 := P.a.p1
  rw [P.a.pp] at h1; linarith

omit [Fintype V] [Fintype J] in
lemma M_empty {φ : (R → L) → ℝ} (h : P.S.E φ = 1) (w : R → L) : P.S.M ∅ φ w = 1 := by
  rw [← h]; unfold Sys.M; simp only [piecewise_empty]

/-- mean of the upper bound over the types -/
lemma up_mean {W : ℝ → ℝ} (hW : ∀ θ, 0 ≤ θ → θ ≤ 1 →
      ∑ i : Fin P.a.T, P.a.ε * (P.a.σ i) ^ (-(θ + P.a.ζ)) ≤ W θ)
    (v : V) (j : J) {T : Finset R} (hT : T ⊆ P.Bl v) (z : R → L) :
    ∑ τ, P.tw v τ * ((P.S.M T (fun y => P.f τ.1 v y * P.h v j y) z + P.a.ξ (P.Bl v).card)
        * ∏ r ∈ T, P.a.kap (rd τ r) (P.θ r (z r)))
      ≤ P.hh W v j T z * (1 / (2 * P.a.D)) ^ T.card := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  have e0 := P.a.ε0
  have A0 : ∀ b, 0 ≤ P.S.M T (fun y => P.f b v y * P.h v j y) z + P.a.ξ (P.Bl v).card := fun b =>
    add_nonneg (P.S.M_nonneg (fun y => mul_nonneg (P.f0 _ _ _) (P.h0 _ _ _)) _ _) (P.a.ξ0 _)
  rw [tw_sum v
    (F1 := fun g => (P.S.M T (fun y => P.f true v y * P.h v j y) z + P.a.ξ (P.Bl v).card)
      * ∏ r ∈ T, P.a.kap (g r).val (P.θ r (z r)))
    (F2 := fun i => (P.S.M T (fun y => P.f false v y * P.h v j y) z + P.a.ξ (P.Bl v).card)
      * ∏ r ∈ T, P.a.kap i.val (P.θ r (z r)))
    (fun g i => by simp [rd]) (fun g i => by simp [rd])]
  unfold hh
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [show P.uT.E (fun g => (P.S.M T (fun y => P.f true v y * P.h v j y) z + P.a.ξ (P.Bl v).card)
        * ∏ r ∈ T, P.a.kap (g r).val (P.θ r (z r)))
        = (P.S.M T (fun y => P.f true v y * P.h v j y) z + P.a.ξ (P.Bl v).card)
          * P.uT.E (fun g => ∏ r ∈ T, P.a.kap (g r).val (P.θ r (z r))) from P.uT.E_smul _ _,
      P.uT.E_prod T fun r i => P.a.kap i.val (P.θ r (z r))]
    have h1 : ∏ r ∈ T, ∑ i : Fin P.a.T, P.uT.α r i * P.a.kap i.val (P.θ r (z r))
        ≤ ∏ r ∈ T, (W (P.θ r (z r)) * (1 / (2 * P.a.D))) := by
      refine prod_le_prod₀ (fun r _ => sum_nonneg fun i _ => mul_nonneg (P.uT.α0 _ _)
        (P.a.kap_nonneg i.2.le _)) fun r _ => ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (hW (P.θ r (z r)) (P.θ0 _ _) (P.θ1 _ _)) (by positivity))
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      change P.a.ε * P.a.kap _ _ = _
      unfold Cst.kap; ring
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (P.pm0 true v) (A0 true))
    rw [prod_mul_distrib, prod_const] at h2
    linarith
  · have h1 : ∑ i : Fin P.a.T, P.a.ε * ((P.S.M T (fun y => P.f false v y * P.h v j y) z
          + P.a.ξ (P.Bl v).card) * ∏ r ∈ T, P.a.kap i.val (P.θ r (z r)))
        ≤ ∑ i : Fin P.a.T, P.a.ε * ((P.S.M T (fun y => P.f false v y * P.h v j y) z
          + P.a.ξ (P.Bl v).card) * (3 ^ T.card * (1 / (2 * P.a.D)) ^ T.card)) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (A0 false)) e0.le
      rw [← mul_pow, ← prod_const]
      refine prod_le_prod₀ (fun r _ => P.a.kap_nonneg i.2.le _) fun r _ => ?_
      refine (P.a.kap_le i.2.le (P.θ0 _ _) (P.θ1 _ _)).trans (le_of_eq (by ring))
    rw [sum_ε] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (P.pm0 false v)
    linarith

/-- **Given the lists.** -/
theorem out_law {c : R → L → ℝ} (H : P.Lst c) (C : P.a.Rare (Fintype.card J)) {W : ℝ → ℝ}
    (hW : ∀ θ, 0 ≤ θ → θ ≤ 1 →
      ∑ i : Fin P.a.T, P.a.ε * (P.a.σ i) ^ (-(θ + P.a.ζ)) ≤ W θ) :
    ∃ Λ, P.Out c W (P.Gm C) P.gm Λ := by
  have hD : 0 < P.a.D := by linarith [P.a.D1]
  have e0 := P.a.ε0
  have hT0 : 0 < P.a.T := by
    rcases Nat.eq_zero_or_pos P.a.T with h | h
    · have := P.a.hT; rw [h] at this; simp at this
    · exact h
  obtain ⟨w⟩ : Nonempty (R → L) := by
    by_contra h'
    have h1 := P.S.wt_sum
    rw [not_nonempty_iff] at h'
    simp at h1
  obtain ⟨Λ, h0, h1, h2, h3⟩ := H.types_law C w
  let Pr' : (V → P.Ty) → Proc R V L J := fun τ => P.proc fun v => (τ v).1
  have hc : ∀ τ, ∃ Λ' : (R → L) → ℝ, (∀ y, 0 ≤ Λ' y) ∧
      (Λ τ ≠ 0 → (Pr' τ).Res (st w c τ) 0 (C.Q ^ P.a.T * (Pr' τ).GT) Λ') := fun τ => by
    by_cases hx : Λ τ = 0
    · exact ⟨fun _ => 0, fun _ => le_rfl, fun h => absurd hx h⟩
    · obtain ⟨Λ', h'⟩ := Proc.Inv.rounds (P := Pr' τ) C P.a.T 0 (Nat.zero_add _) (st w c τ)
        (inv0 H w τ (h2 τ hx).1)
      exact ⟨Λ', h'.nn, fun _ => h'⟩
  choose Λ' hn hr using hc
  have hsup : ∀ z, ∑ x, Λ x * Λ' x z ≠ 0 → ∃ x, Λ x ≠ 0 ∧ Λ' x z ≠ 0 := fun z hz => by
    obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero hz
    exact ⟨x, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩
  have halv : ∀ z, ∑ x, Λ x * Λ' x z ≠ 0 → ∀ r, c r (z r) ≠ 0 := fun z hz r => by
    obtain ⟨x, hx, hz'⟩ := hsup z hz
    exact (hr x hx).alv z hz' r (Nat.zero_le _)
  have hαc : ∀ r t, 0 ≤ P.S.α r t * c r t := fun r t => mul_nonneg (P.S.α0 _ _) (H.c0 _ _)
  have hW0 : ∀ θ, 0 ≤ θ → θ ≤ 1 → 0 ≤ W θ := fun θ a0 a1 =>
    (sum_nonneg fun i _ => mul_nonneg e0.le (Real.rpow_nonneg (P.a.σ_pos i.2.le).le _)).trans
      (hW θ a0 a1)
  have hh0 : ∀ v j T z, 0 ≤ P.hh W v j T z := fun v j T z => by
    have A0 : ∀ b, 0 ≤ P.S.M T (fun y => P.f b v y * P.h v j y) z + P.a.ξ (P.Bl v).card := fun b =>
      add_nonneg (P.S.M_nonneg (fun y => mul_nonneg (P.f0 _ _ _) (P.h0 _ _ _)) _ _) (P.a.ξ0 _)
    exact add_nonneg (mul_nonneg (mul_nonneg (P.pm0 _ _) (A0 _)) (prod_nonneg fun r _ =>
      hW0 _ (P.θ0 _ _) (P.θ1 _ _))) (mul_nonneg (mul_nonneg (P.pm0 _ _) (A0 _)) (by positivity))
  refine ⟨fun z => ∑ x, Λ x * Λ' x z, ⟨fun z => ?_, ?_, halv, fun z hz => ?_, fun z hz v => ?_,
    fun B j T z hT => ?_, fun v y => ?_⟩⟩
  · exact sum_nonneg fun x _ => mul_nonneg (h0 x) (hn x z)
  · have := Proc.mix_sum Λ Λ' fun _ => 1
    simp only [mul_one] at this
    rw [this, ← h1]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : Λ x = 0
    · rw [hx, zero_mul]
    · rw [(hr x hx).one, mul_one]
  · obtain ⟨x, hx, hz'⟩ := hsup z hz
    exact (hr x hx).ok z hz'
  · obtain ⟨x, hx, hz'⟩ := hsup z hz
    have h5 : P.f (x v).1 v z ≠ 0 := (hr x hx).den z hz' v
    have h6 := (h2 x hx).2 v
    have h7 : 0 < P.pm (x v).1 v * P.f (x v).1 v z :=
      mul_pos (lt_of_le_of_ne (P.pm0 _ _) h6.symm) (lt_of_le_of_ne (P.f0 _ _ _) h5.symm)
    have h8 := mul_nonneg (P.pm0 true v) (P.f0 true v z)
    have h9 := mul_nonneg (P.pm0 false v) (P.f0 false v z)
    unfold ν
    cases hb : (x v).1 <;> rw [hb] at h7 <;> linarith
  · -- upper bound
    by_cases hz : ∀ v ∈ B, ∀ r ∈ T v, c r (z r) ≠ 0
    swap
    · push Not at hz
      obtain ⟨v, hv, r, hr', h5⟩ := hz
      refine le_trans (le_of_eq (sum_eq_zero fun x _ => ?_)) (mul_nonneg (pow_nonneg ?_ _)
        (prod_nonneg fun v _ => mul_nonneg (hh0 _ _ _ _) (prod_nonneg fun r _ => hαc _ _)))
      · by_cases hx : ∑ τ, Λ τ * Λ' τ x = 0
        · beta_reduce; rw [hx, zero_mul]
        · rw [prod_eq_zero hv, mul_zero]
          rw [ind_false, zero_mul]
          intro h
          exact halv x hx r (by rw [h r hr']; exact h5)
      · unfold Gm
        exact mul_nonneg (pow_nonneg (by linarith [C.Q1]) _) (Real.exp_pos _).le
    have hac : ∀ v ∈ B, ∏ r ∈ T v, P.S.α r (z r) * c r (z r) = (1 / (2 * P.a.D)) ^ (T v).card :=
      fun v hv => by
        rw [← prod_const]
        exact prod_congr rfl fun r hr => (H.val _ _).resolve_left (hz v hv r hr)
    have hpc : ∀ v ∈ B, P.hh W v (j v) (T v) z * ∏ r ∈ T v, P.S.α r (z r) * c r (z r)
        = P.hh W v (j v) (T v) z * (1 / (2 * P.a.D)) ^ (T v).card := fun v hv => by rw [hac v hv]
    rw [prod_congr rfl hpc]
    refine le_trans (le_of_eq (Proc.mix_sum Λ Λ' _)) ?_
    let pt : V → P.Ty → ℝ := fun v τ =>
      (P.S.M (T v) (fun y => P.f τ.1 v y * P.h v (j v) y) z + P.a.ξ (P.Bl v).card)
        * ∏ r ∈ T v, P.a.kap (rd τ r) (P.θ r (z r))
    have pt0 : ∀ v τ, 0 ≤ pt v τ := fun v τ => mul_nonneg
      (add_nonneg (P.S.M_nonneg (fun y => mul_nonneg (P.f0 _ _ _) (P.h0 _ _ _)) _ _) (P.a.ξ0 _))
      (prod_nonneg fun r _ => P.a.kap_nonneg (rd_lt τ r).le _)
    have hpot : ∀ τ v, (Pr' τ).pot (st w c τ) 0 ((Pr' τ).kp z) v (j v) (T v) z = pt v (τ v) :=
      fun τ v => by
        unfold Proc.pot Proc.n
        rw [A_zero, sdiff_empty, sdiff_empty]
        congr 1
        · congr 1
          exact Sys.rat_zero (P.f1 _ _) _ _ _ _
        · refine prod_congr rfl fun r hr => ?_
          have h5 : (st w c τ).ρ r = rd (τ v) r := by
            change rd (τ (P.β r)) r = _
            rw [mem_Bl.1 (hT v hr)]
          unfold Proc.kp
          rw [h5]
          change P.a.kap (min _ P.a.T) _ = _
          rw [min_eq_left (rd_lt _ r).le]
          rfl
    have GT0 : 0 ≤ C.Q ^ P.a.T * Real.exp (48 * P.a.k * (P.a.K' + 1) * P.a.p) :=
      mul_nonneg (pow_nonneg (by linarith [C.Q1]) _) (Real.exp_pos _).le
    have s1 : ∑ x, Λ x * ∑ y, Λ' x y * ∏ v ∈ B, (ind (∀ r ∈ T v, y r = z r) * P.h v (j v) y)
        ≤ ∑ x, Λ x * ((C.Q ^ P.a.T * Real.exp (48 * P.a.k * (P.a.K' + 1) * P.a.p)) ^ B.card
          * ∏ v ∈ B, pt v (x v)) := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : Λ x = 0
      · rw [hx, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (h0 x)
      have h5 := (hr x hx).up B j T z hT
      simp only [hpot] at h5
      exact h5
    refine s1.trans ?_
    have s2 : ∑ x, Λ x * ((C.Q ^ P.a.T * Real.exp (48 * P.a.k * (P.a.K' + 1) * P.a.p)) ^ B.card
          * ∏ v ∈ B, pt v (x v))
        = (C.Q ^ P.a.T * Real.exp (48 * P.a.k * (P.a.K' + 1) * P.a.p)) ^ B.card
          * ∑ x, Λ x * ∏ v ∈ B, pt v (x v) := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [s2]
    have s3 := h3 B (fun x => ∏ v ∈ B, pt v (x v)) (fun x => prod_nonneg fun v _ => pt0 _ _)
      fun x x' h => prod_congr rfl fun v hv => by rw [h v hv]
    rw [P.tsys.E_prod B pt] at s3
    have s4 : ∏ v ∈ B, ∑ τ, P.tsys.α v τ * pt v τ
        ≤ ∏ v ∈ B, P.hh W v (j v) (T v) z * (1 / (2 * P.a.D)) ^ (T v).card :=
      prod_le_prod₀ (fun v _ => sum_nonneg fun τ _ => mul_nonneg (P.tsys.α0 _ _) (pt0 _ _))
        fun v _ => up_mean hW v (j v) (hT v) z
    have q0 : 0 ≤ 1 + 4 * C.m * C.p₀ := by linarith [C.one_le]
    have q1 : 1 + 4 * C.m * C.p₀ ≤ C.Q := by
      have := C.pow_le C.m1; rwa [pow_one] at this
    have s5 := s3.trans (mul_le_mul (pow_le_pow_left₀ q0 q1 _) s4
      (prod_nonneg fun v _ => sum_nonneg fun τ _ => mul_nonneg (P.tsys.α0 _ _) (pt0 _ _))
      (pow_nonneg (q0.trans q1) _))
    refine (mul_le_mul_of_nonneg_left s5 (pow_nonneg GT0 _)).trans (le_of_eq ?_)
    unfold Gm
    rw [← mul_assoc, ← mul_pow]
    congr 2; ring
  · -- lower bound
    beta_reduce
    rw [Proc.mix_sum Λ Λ' fun x => ind (∀ r ∈ P.Bl v, x r = y r)]
    have hk := P.a.k1
    have hk' : (1 : ℝ) ≤ P.a.k := by exact_mod_cast hk
    have kε := kε1 (P := P)
    have kε0 : 0 < P.a.k * P.a.ε := by positivity
    have pc0 : 0 ≤ ∏ r ∈ P.Bl v, P.S.α r (y r) * c r (y r) := prod_nonneg fun r _ => hαc _ _
    have g1 : 0 ≤ 1 - 4 * P.a.k * P.a.ε := by linarith
    have g2 : 0 ≤ 1 - 10 * P.a.k ^ 2 * P.a.ε ^ 2 := by nlinarith
    let γ₀ := (1 - 4 * P.a.k * P.a.ε) ^ P.a.k * (1 - 10 * P.a.k ^ 2 * P.a.ε ^ 2) ^ P.a.T
    have γ0 : 0 ≤ γ₀ := mul_nonneg (pow_nonneg g1 _) (pow_nonneg g2 _)
    have s1 : ∀ x, Λ x * P.f (x v).1 v y * (γ₀ * ∏ r ∈ P.Bl v, P.S.α r (y r) * c r (y r))
        ≤ Λ x * ∑ z, Λ' x z * ind (∀ r ∈ P.Bl v, z r = y r) := fun x => by
      by_cases hx : Λ x = 0
      · rw [hx, zero_mul, zero_mul, zero_mul]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (h0 x)
      have h5 := (hr x hx).lo v y (fun r _ => (rd_lt _ r).ne) (fun r hr => by
        rw [A_zero, empty_inter] at hr; exact absurd hr (notMem_empty _))
      refine le_trans ?_ h5
      have h6 : (Pr' x).lowv (st w c x) 0 v y
          = P.f (x v).1 v y * ∏ r ∈ P.Bl v, P.S.α r (y r) * c r (y r) := by
        unfold Proc.lowv
        rw [A_zero, empty_inter, sdiff_empty]
        congr 1
        change P.f (x v).1 v y / P.S.M ∅ (P.f (x v).1 v) w = _
        rw [M_empty (P.f1 _ _), div_one]
      have h7 : γ₀ ≤ (Pr' x).gam 0 ((Pr' x).n (st w c x) 0 v) := by
        unfold Proc.gam
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg g2 _)
        refine pow_le_pow_of_le_one g1 (by linarith) ?_
        exact (card_le_card sdiff_subset).trans (P.size v)
      rw [h6]
      have := mul_le_mul_of_nonneg_right h7 (mul_nonneg (P.f0 (x v).1 v y) pc0)
      linarith
    refine le_trans ?_ (sum_le_sum fun x _ => s1 x)
    rw [← sum_mul]
    have s2 : (1 - P.a.ε) * P.ν v y ≤ ∑ x, Λ x * P.f (x v).1 v y := by
      rcases P.νη v y with h | h
      · change P.ν v y = 0 at h
        rw [h, mul_zero]
        exact sum_nonneg fun x _ => mul_nonneg (h0 x) (P.f0 _ _ _)
      · change P.a.η₂ ≤ P.ν v y at h
        have q1 := C.one_le
        have h5 := P.tsys.law_lower h1 (A := {v}) (Q := 1 + 4 * C.m * C.p₀) (F := P.a.K)
          (fun f f0 fd => by have := h3 {v} f f0 fd; rwa [card_singleton, pow_one] at this)
          q1 (f := fun x => P.f (x v).1 v y) (fun x => P.f0 _ _ _) (fun x => P.fK _ _ _)
          (fun x x' h => by beta_reduce; rw [h v (mem_singleton_self v)])
        have h6 : P.tsys.E (fun x => P.f (x v).1 v y) = P.ν v y := by
          rw [P.tsys.E_row v fun τ => P.f τ.1 v y]
          change ∑ τ, P.tw v τ * P.f τ.1 v y = _
          rw [tw_sum v (F1 := fun _ => P.f true v y) (F2 := fun _ => P.f false v y)
            (fun _ _ => rfl) (fun _ _ => rfl), P.uT.E_const, sum_ε]
          rfl
        rw [h6] at h5
        refine le_trans ?_ h5
        have hK0 : 0 < P.a.K := by linarith [P.a.K1]
        have h7 : 4 * C.m * C.p₀ ≤ P.a.ε * (P.a.η₂ / (2 * P.a.K)) := by
          have h8 := C.pow_le C.m1
          rw [pow_one] at h8
          have h9 : C.Q ≤ _ := C.tiny
          have h10 : (1 / (2 * P.a.D)) ^ P.a.k ≤ 1 := by
            refine pow_le_one₀ (by positivity) ?_
            rw [div_le_one (by positivity)]; linarith [P.a.D1]
          have h11 : P.a.ε * ((1 / (2 * P.a.D)) ^ P.a.k * P.a.η₂ / (2 * P.a.K))
              ≤ P.a.ε * (P.a.η₂ / (2 * P.a.K)) := by
            refine mul_le_mul_of_nonneg_left ?_ e0.le
            exact div_le_div_of_nonneg_right (mul_le_of_le_one_left P.a.η20.le h10) (by positivity)
          linarith
        have h8 : (1 + 4 * C.m * C.p₀ - 1) * P.a.K ≤ P.a.ε * P.ν v y := by
          have h9 := mul_le_mul_of_nonneg_right h7 hK0.le
          have h10 : P.a.ε * (P.a.η₂ / (2 * P.a.K)) * P.a.K = P.a.ε * P.a.η₂ / 2 := by
            field_simp
          have h11 := mul_le_mul_of_nonneg_left h e0.le
          have := mul_pos e0 P.a.η20
          linarith
        linarith
    have := mul_le_mul_of_nonneg_right s2 (mul_nonneg γ0 pc0)
    refine le_trans (le_of_eq ?_) this
    unfold gm; ring

end Dat
end
end Thick

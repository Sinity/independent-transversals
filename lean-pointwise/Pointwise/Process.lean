import Pointwise.Rounds

/-!
# The law of the process

`process`: Proposition 2.7 with the constants chosen. For `m ≥ 1` given labels the bound is
`(1 + ω) ^ m * ((1 + 2 κ) ln 2 + ω) ^ (m - 1) / (L₀ D ^ (m - 1))`.
-/

set_option linter.unusedSectionVars false

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

/-- The number of rounds: `T = K N` with `ε = 1 / N`. -/
lemma exists_rounds {ω : ℝ} (ω0 : 0 < ω) : ∃ (ε : ℝ) (T : ℕ), 0 < ε ∧ ε ≤ 1 / 1000 ∧
    400 * ε ≤ ω / 8000 ∧ (1 - ε) ^ T ≤ ω / 8000 ∧ 1000 * ε ^ 2 * T ≤ ω / 8 := by
  obtain ⟨K, hK⟩ := exists_nat_ge (Real.log (8000 / ω))
  obtain ⟨N, hN⟩ := exists_nat_ge (1000 + 3200000 / ω + 8000 * K / ω)
  have a1 : 0 < 3200000 / ω := by positivity
  have a2 : 0 ≤ 8000 * K / ω := by positivity
  have N0 : (0 : ℝ) < N := by linarith
  refine ⟨1 / N, K * N, by positivity, ?_, ?_, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · rw [mul_one_div, div_le_div_iff₀ N0 (by norm_num)]
    have := (div_le_iff₀ ω0).1 (by linarith : 3200000 / ω ≤ N)
    linarith
  · have h1 : (0 : ℝ) ≤ 1 - 1 / N := by
      rw [sub_nonneg, div_le_one N0]; linarith
    calc _ ≤ Real.exp (-(1 / N)) ^ (K * N) :=
          pow_le_pow_left₀ h1 (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (-K) := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; field_simp
      _ ≤ Real.exp (-Real.log (8000 / ω)) := Real.exp_le_exp.2 (neg_le_neg hK)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  · have := (div_le_iff₀ ω0).1 (by linarith : 8000 * K / ω ≤ N)
    have e : 1000 * (1 / (N : ℝ)) ^ 2 * (K * N : ℕ) = 1000 * K / N := by
      push_cast; field_simp
    rw [e, div_le_div_iff₀ N0 (by norm_num)]
    linarith

theorem process {ω κ : ℝ} (ω0 : 0 < ω) (ω1 : ω ≤ 1) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 10) :
    ∃ D₁ : ℝ, 8 ≤ D₁ ∧ ∀ D, D₁ ≤ D → ∀ {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
      [Nonempty α] (G : SimpleGraph (ι × α)), (∀ r a b, ¬ G.Adj (r, a) (r, b)) →
      ∀ L₀, (2 - κ) * D ≤ L₀ → L₀ ≤ 3 * D → ∀ Λ, Inv G L₀ (3 * D) D (9 * cr D ^ 2) Λ →
      ∃ P, Sol G Λ (fun m => (1 + ω) ^ m * ((1 + 2 * κ) * Real.log 2 + ω) ^ (m - 1)
        / (L₀ * D ^ (m - 1))) ω P := by
  obtain ⟨ε, T, ε0, ε1, e400, uT, eT⟩ := exists_rounds ω0
  obtain ⟨D₁, D8, hD₁⟩ := exists_scale ε0
  refine ⟨D₁, D8, fun D hD ι α _ _ _ _ G hrow L₀ hL LU Λ hΛ => ?_⟩
  obtain ⟨s1, sε, small⟩ := hD₁ D hD
  have D0 : 0 < D := by linarith
  have ε20 := sq_nonneg ε
  set v := (1 - ε) ^ T with hv
  have v0 : 0 ≤ v := pow_nonneg (by linarith) _
  have T0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  set κ' := κ + ω / 10 with hκ
  have low : ∀ i ≤ T, (1 + (1 - ε) ^ i - κ') * D ≤ LL ε D L₀ i := fun i hi => by
    have h1 : 800 * ε ^ 2 * i ≤ ω / 10 := by
      have : (i : ℝ) ≤ T := by exact_mod_cast hi
      have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 800 * ε ^ 2)
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 D0.le
    unfold LL; rw [hκ]; linarith
  have lT := low T le_rfl
  rw [← hv] at lT
  set LT := LL ε D L₀ T with hLT
  have lT' : 4 / 5 * D ≤ LT := by nlinarith
  have LT0 : 0 < LT := by linarith
  have LTU : LT ≤ 3 * D := by
    have : 0 ≤ 800 * ε ^ 2 * T * D := by positivity
    have : 0 ≤ (1 - (1 - ε) ^ T) * D :=
      mul_nonneg (sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))) D0.le
    rw [hLT]; unfold LL; linarith
  -- the last step
  set η := ω / 500 with hη
  have hDD : DD ε D T ≤ ω / 4000 * D := by
    unfold DD; rw [← hv]; exact mul_le_mul_of_nonneg_right (by linarith) D0.le
  have DD0 : 0 ≤ DD ε D T := by unfold DD; rw [← hv]; positivity
  have H : Cl G D (9 * cr D ^ 2) LT (DD ε D T) (D / LT) (Real.exp (8 * η)) (4 * η) :=
    fun Λ hΛ => by
      obtain ⟨P, hP⟩ := last hrow hΛ (by linarith) LTU DD0 (by positivity : 0 ≤ η)
        (by rw [hη]; linarith) (by
          have h1 : (4 / 5 * D) ^ 2 ≤ LT ^ 2 := pow_le_pow_left₀ (by positivity) lT' 2
          calc 3 * D * DD ε D T ≤ 3 * D * (ω / 4000 * D) := by gcongr
            _ ≤ η * (4 / 5 * D) ^ 2 := by
                rw [hη]; have : 0 ≤ ω * D ^ 2 := by positivity
                nlinarith
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity))
      refine ⟨P, hP.mono (fun m _ => le_of_eq ?_) le_rfl⟩
      have e1 : D / (LT * (D / LT)) = 1 := by field_simp
      have e2 : Real.exp (8 * η) * (D / LT) / D = Real.exp (8 * η) / LT := by field_simp
      rw [e1, e2, one_mul]
  obtain ⟨g, g1, g2, g3⟩ := rounds hrow ε0 ε1 (by linarith) LU low (by positivity)
    (by rw [hκ]; linarith) s1 sε small le_rfl (Real.one_le_exp (by positivity))
    (by positivity) (by rw [hη]; linarith) H T le_rfl
  rw [Nat.sub_self] at g1 g2 g3
  have L00 : LL ε D L₀ 0 = L₀ := by unfold LL; simp
  rw [L00] at g1 g3
  rw [pow_zero, one_mul, show (1 : ℝ) + 1 = 2 by norm_num, ← hv] at g2
  have L0 : 0 < L₀ := by nlinarith
  have g0 : 0 < g := (div_pos D0 L0).trans_le g1
  obtain ⟨P, hP⟩ := g3 Λ (hΛ.mono (by unfold DD; rw [pow_zero]; nlinarith))
  -- the constants
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ)); linarith
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have g4 : g ≤ (1 + 2 * κ) * Real.log 2 + ω := by
    have h1 : v * (D / LT) ≤ ω / 8000 * 2 := by
      refine mul_le_mul uT ?_ (by positivity) (by positivity)
      rw [div_le_iff₀ LT0]; linarith
    rw [hκ] at g2
    nlinarith
  have A2 : (1 + 1000 * ε ^ 2) ^ T * Real.exp (8 * η) ≤ 1 + ω := by
    calc _ ≤ Real.exp (1000 * ε ^ 2) ^ T * Real.exp (8 * η) := by
          gcongr; rw [add_comm]; exact Real.add_one_le_exp _
      _ = Real.exp (1000 * ε ^ 2 * T + 8 * η) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (ω / 2) := Real.exp_le_exp.2 (by rw [hη]; linarith)
      _ ≤ _ := by
          have h5 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := ω / 2)
            (by rw [abs_of_nonneg (by positivity)]; linarith))).2
          nlinarith
  refine ⟨P, hP.mono (fun m hm => ?_) (by rw [hη]; linarith)⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set A := (1 + 1000 * ε ^ 2) ^ T * Real.exp (8 * η) with hA
  have A0 : 0 ≤ A := by positivity
  calc D / (L₀ * g) * (A * g / D) ^ (n + 1) = A ^ (n + 1) * g ^ n / (L₀ * D ^ n) := by
        rw [div_pow, mul_pow, pow_succ g, pow_succ D]; field_simp
    _ ≤ _ := by gcongr

end
end Pointwise

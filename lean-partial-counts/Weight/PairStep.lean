import Weight.PairPoly

/-! # One more row with the joint price

Specialization of Weight.err_step. The systems, deletions, shares and
propagated error vector are unchanged. Keep both one-row estimates in
the quadratic term until the covariance has been absorbed. -/

open Finset Function FreeLabel NTCoeff Neutral
open scoped Classical
namespace Weight.Pair

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {μ : (Σ r, L r) → ℝ}

/-- The scalar conditions for the step from `n` to `n + 1` rows. -/
structure Step (r M h γ : ℝ) (n : ℕ) (g q : ℝ) : Prop where
  ex : ∃ κ U T K f : ℝ, 0 ≤ f ∧ (↑(n+1:ℕ):ℝ)-2 ≤ f * ↑(n+1:ℕ) ∧
    (n = 1 ∧ κ = 0 ∨ 2 ≤ n ∧ (κ = 2 ∨ (n ≤ 3 ∧ κ = 1))) ∧ 0 < U ∧ U ≤ M ∧
    U * (1/r - r + del r n) ≤ 1 ∧ 0 ≤ T ∧ ((1-r) + del r (n+1))*r^4 - (1-r)^4 ≤ T ∧ 0 ≤ K ∧
    fee r ((1-r) + del r (n+1)) (κ * ((1+r^2)/r * del r n)) T M f ≤ K ∧
    K*M*U/2 + r*γ*((M-U)*g) ≤ q*(1+r*U) ∧ K*M^2/2 ≤ q*(1+r*M)

theorem err_step {r b M h h' γ g q : ℝ} (B : Base r b M h γ) {n : ℕ} (C : Step r M h γ n g q)
    (hh : (1-r) - b + del r (n+1) ≤ h')
    (hμ : Partial G μ) {e : (Σ r, L r) → ℝ} (hg : 0 ≤ g) (he : ∀ v, 0 ≤ e v ∧ e v ≤ g) (hq : 0 ≤ q)
    (ih : ∀ A : Finset R, #A = n → Err G μ r e A) {A : Finset R} (hA : #A = n+1) :
    Err G μ r (next G μ e h' γ q) A := by
  intro y D
  obtain ⟨κ, U, T, K, f, hf, hfrac, hκ, hU, hUM, hU1, hT, h4, hK, hKq, hQ, hQfull⟩ := C.ex
  have hr := B.pos
  have h1 := B.lt
  have hM := B.crude.M_pos
  have hs : 0 < r/(1-r) := div_pos hr (by linarith)
  have hp := partial_off hμ D
  set m := off D μ with hm
  set S := nbr G y with hSd
  have h0 := partial_off hp S
  have hS : ∑ k ∈ A, mark S m k ≤ 1 := load_part_le hp A y
  have hu0 := mark_nonneg hp.nonneg S
  have hroom := room_bounds (G := G) hp.rows A
  set W := rest G m r S A with hW
  have hW0 (B : Finset R) : 0 < W B := count_pos h0.nonneg (vac_pos hs h0.rows) _
  have hn1 : 1 ≤ n := by rcases hκ with h | h <;> omega
  have hdn := del_pos hr n
  have hdn1 := del_pos hr (n+1)
  have hd2 : del r (n+1) ≤ del r 2 := del_anti hr h1.le (by omega)
  have hce (i : R) (hi : i ∈ A) : #(A.erase i) = n := by rw [card_erase_of_mem hi, hA]; rfl
  have hquot : ∀ B ⊆ A, ∀ i ∈ A, i ∉ B → W (insert i B) ≤ M * W B := by
    intro B' _ i hi hiB
    have e : A \ insert i B' = (A \ B').erase i := by
      ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    simp only [hW, rest, e]
    exact crude_quot B.crude (mem_sdiff.mpr ⟨hi, hiB⟩) h0 (vac_ge hr h1 B.le h0)
  set E : R → ℝ := err (off S m) e with hE
  have hEb (i : R) : 0 ≤ E i ∧ E i ≤ 2*g := err_le h0.nonneg h0.rows hg he i
  -- the sum over the deleted rows
  have main : ∑ i ∈ A, mark S m i * ((1/r - r + del r n * room G m A) * W {i} - W ∅) ≤
      κ * ((1+r^2)/r * del r n) * coeff A (mark S m) W 2 + ∑ i ∈ A, mark S m i * (E i * W {i}) -
        ∑ i ∈ A, mark S m i * max (W ∅ - W {i}/U) 0 := by
    rcases hκ with ⟨rfl, rfl⟩ | ⟨hn2, hκ⟩
    · rw [zero_mul, zero_mul, zero_add, ← sum_sub_distrib]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hu0 i)
      obtain ⟨k, hk⟩ := card_eq_one.mp (hce i hi)
      have hik : i ≠ k := by
        rintro rfl
        exact notMem_erase i A (hk ▸ mem_singleton_self i)
      have hAe : A = {i, k} := by rw [← insert_erase hi, hk]
      have two := up_two hr h1 B.sq hik hp S (by rw [← hAe]; exact hS)
      rw [count_strip_off, count_strip_off, ← hAe] at two
      have w1 : W {i} = FreeLabel.count G (off S m) (vac (r/(1-r)) (off S m)) {k} := by
        simp only [hW, rest, sdiff_singleton_eq_erase, hk]
      have w0 : W ∅ = FreeLabel.count G (off S m) (vac (r/(1-r)) (off S m)) A := by
        simp only [hW, rest, sdiff_empty]
      rw [← w1, ← w0] at two
      have p := mul_nonneg (hEb i).1 (hW0 {i}).le
      rcases le_total (W ∅ - W {i}/U) 0 with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']
        have b1 : (1/r - r + del r 1) * W {i} ≤ W {i}/U := by
          rw [le_div_iff₀ hU]
          have := mul_le_mul_of_nonneg_right hU1 (hW0 {i}).le
          linarith
        have b2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hdn.le hroom.2) (hW0 {i}).le
        linarith
    · refine main_sum hr h1 hA hn2 hp S hS hκ hU hU1 (fun i _ => (hEb i).1) fun i hi => ?_
      have := err_drop (e := e) (η := 13/100) hr h1 hi hp S hS
        (by rw [hce i hi]; linarith [B.half, del_anti hr h1.le hn2]) (by
          have low := err_low (e := e) (η := 13/100) hr h1 hi h0 (fun a => by
            have := ih (A.erase i) (hce i hi) ⟨i, a⟩ (D ∪ S)
            rw [← off_off, ← hm] at this
            exact this)
          simpa only [rest, sdiff_singleton_eq_erase, sdiff_empty] using low)
      rw [hce i hi] at this
      exact this
  have hP : 0 ≤ κ * ((1+r^2)/r * del r n) := by
    have : 0 ≤ κ := by rcases hκ with ⟨-, rfl⟩ | ⟨-, rfl | ⟨-, rfl⟩⟩ <;> norm_num
    positivity
  set A0 := (1-r) + del r (n+1) * room G m A with hA0
  have hA0' : A0 ≤ (1-r) + del r (n+1) := by
    have := mul_le_of_le_one_right hdn1.le hroom.2
    linarith
  have hA00 : 0 ≤ A0 := by have := mul_nonneg hdn1.le hroom.1; linarith

  have test : A0*r^4 - (1-r)^4 ≤ T := by
    have := mul_le_mul_of_nonneg_right hA0' (by positivity : 0 ≤ r^4)
    linarith
  obtain ⟨-, x2, x3⟩ := expand hr h1 hp S hS hM.le B.M6 hquot
    (fun i _ => (hEb i).1) hP hT test main
  have x1 := loss_poly hr h1 (fun i _ => hu0 i) hS (fun B _ => (hW0 B).le) hM.le B.M6
    hquot hroom.1 hroom.2 hdn1.le hdn.le (del_anti hr h1.le (Nat.zero_le _)) (del_rel hr n)
    (fun i _ => (hEb i).1) hP hT test (by omega) hM hf (by rwa [hA]) main
  rw [← hA0] at x1
  rw [← hW] at x2 x3
  rw [x3] at x1
  set X := poly A (mark S m) W r with hX
  set Y := FreeLabel.count G (off S m) (vac (r/(1-r)) m) A with hY
  set σ := ∑ i ∈ A, mark S m i with hσ
  have hY0 : 0 ≤ Y := (count_pos h0.nonneg (vac_pos hs hp.rows) _).le
  have hc := (count_pos (G := G) hp.nonneg (vac_pos hs hp.rows) A)
  have hX0 : 0 < X := hc.trans_le x2
  have hW00 := hW0 ∅
  -- it is enough to compare with the freed system
  set x := A0 + 13/100*(1-σ) - Y/X with hx
  suffices hxe : x ≤ next G μ e h' γ q y by
    rw [hA]
    rcases le_total (A0 + 13/100*(1-σ) - next G μ e h' γ q y) 0 with h1' | h1'
    · exact (mul_nonpos_of_nonpos_of_nonneg h1' hc.le).trans hY0
    · refine (mul_le_mul_of_nonneg_left x2 h1').trans ?_
      have : A0 + 13/100*(1-σ) - next G μ e h' γ q y ≤ Y/X := by linarith
      exact (le_div_iff₀ hX0).mp this
  have hu (i : R) : mark S m i ≤ mark (nbr G y) μ i := mark_off_le hμ.nonneg _ D i
  have hEμ (i : R) : E i ≤ err (off (nbr G y) μ) e i := sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
    (by rw [hm, hSd, off_comm]; exact off_le (off_nonneg hμ.nonneg _) D _) (he _).1
  have hp0 := pairs_nonneg (A := A) hu0
  have hpm : pairs A (mark S m) ≤ pairs univ (mark (nbr G y) μ) := pairs_mono hu0 hu
  have hsm : ∑ i ∈ A, mark S m i * E i ≤ ∑ i, mark (nbr G y) μ i * err (off (nbr G y) μ) e i :=
    (sum_le_sum fun i _ => mul_le_mul (hu i) (hEμ i) (hEb i).1 ((hu0 i).trans (hu i))).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ =>
        mul_nonneg ((hu0 i).trans (hu i)) ((hEb i).1.trans (hEμ i)))
  have hx' : x ≤ (1-r) - b + del r (n+1) := by
    have c' := crude B.crude A (strip G S) m (partial_strip hp S) (vac (r/(1-r)) m)
      (vac_ge hr h1 B.le hp) S hS
    rw [count_strip_off, ← hY, ← hσ] at c'
    have e1 : FreeLabel.count (strip G S) m (vac (r/(1-r)) m) A = X := by
      rw [count_isolated, hX, poly, show (fun k => vac (r/(1-r)) m k + mark S m k) =
        fun k => vac (r/(1-r)) (off S m) k + r * mark S m k from funext fun k => by
          simp only [vac_eq hr h1, mass_off]; ring]
      have hW' (B : Finset R) : W B =
          FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) (A \ B) := by
        rw [hW, rest, count_strip_off]
      simp only [hW']
      exact count_add (strip G S) (vac (r/(1-r)) (off S m)) (fun k => r * mark S m k) A (off S m)
    rw [e1] at c'
    have := (le_div_iff₀ hX0).mpr c'
    linarith
  have hxh : x ≤ h := by linarith [B.h_ge]
  refine le_min (hx'.trans hh) ?_
  have hq0 : 0 ≤ q * pairs univ (mark (nbr G y) μ) := mul_nonneg hq (hp0.trans hpm)
  have hs0 : 0 ≤ ∑ i ∈ A, mark S m i * E i := sum_nonneg fun i _ => mul_nonneg (hu0 i) (hEb i).1
  rcases le_total x 0 with hx0 | hx0
  · have := mul_nonneg B.γ_nonneg (hs0.trans hsm)
    linarith
  -- Preserve the dependence on the two one-row ratios.
  let pairRatio i k := min (max (W {i}/W ∅) U) (max (W {k}/W ∅) U)
  have hc2 : 2 * coeff A (mark S m) W 2 ≤ M * joint A (mark S m) pairRatio * W ∅ :=
    coeff_min (fun i _ => hu0 i) hW00 hM.le hquot
  have hc20 : 0 ≤ coeff A (mark S m) W 2 :=
    coeff_nonneg (fun i _ => hu0 i) (fun B _ => (hW0 B).le) 2
  have hquad : fee r A0 (κ * ((1+r^2)/r * del r n)) T M f ≤ K := by
    refine le_trans ?_ hKq
    unfold fee
    have : 0 ≤ M^3/60/(1-M/6) := div_nonneg (by positivity) (by linarith [B.M6])
    gcongr
  have hexp := poly_exp (s := A) (u := mark S m) (W := W) (fun i _ => hu0 i) hS
    (fun B _ => (hW0 B).le) hM hquot hr.le
  rw [← hX] at hexp
  have hlow : (1 + r * ∑ i ∈ A, mark S m i * (W {i}/W ∅)) * W ∅ ≤ X := by
    have e1 : coeff A (mark S m) W 1 = ∑ i ∈ A, mark S m i * W {i} := by
      simp [coeff, powersetCard_one]
    have e0 : coeff A (mark S m) W 0 = W ∅ := by simp [coeff]
    have : ∑ j ∈ range 2, coeff A (mark S m) W j * r^j ≤ X := by
      rw [hX, poly_eq]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ =>
        mul_nonneg (coeff_nonneg (fun i _ => hu0 i) (fun B _ => (hW0 B).le) j) (by positivity)
    simp only [sum_range_succ, sum_range_zero, e0, e1, pow_zero, pow_one, mul_one, zero_add] at this
    refine le_trans (le_of_eq ?_) this
    rw [add_mul, one_mul, mul_assoc, sum_mul, mul_comm _ r]
    congr 2
    exact sum_congr rfl fun i _ => by field_simp
  set c0 := W ∅ with hc0
  set κ' := 1 - A0 - 13/100 * Real.exp (r*M) with hκ'
  have hgap : h*(r*M) ≤ κ' := by linarith [B.gap]
  have hJ : ∑ i ∈ A, mark S m i * max (c0 - W {i}/U) 0 =
      (∑ i ∈ A, mark S m i * max (1 - W {i}/c0/U) 0) * c0 := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, max_mul_of_nonneg _ _ hW00.le, zero_mul]
    congr 2
    field_simp
  have hEs : ∑ i ∈ A, mark S m i * (E i * W {i}) =
      (∑ i ∈ A, mark S m i * (E i * (W {i}/c0))) * c0 := by
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by field_simp
  have hJ0 : 0 ≤ ∑ i ∈ A, mark S m i * max (1 - W {i}/c0/U) 0 :=
    sum_nonneg fun i _ => mul_nonneg (hu0 i) (le_max_right _ _)
  rw [hJ, hEs] at x1
  have key : x * (1 + r * ∑ i ∈ A, mark S m i * (W {i}/c0)) ≤ -κ' * (1-σ) +
      K*M/2 * joint A (mark S m) pairRatio + r * ∑ i ∈ A, mark S m i * (E i * (W {i}/c0)) -
        κ' * ∑ i ∈ A, mark S m i * max (1 - W {i}/c0/U) 0 := by
    rw [← mul_le_mul_iff_left₀ hW00]
    have y1 : x * (1 + r * ∑ i ∈ A, mark S m i * (W {i}/c0)) * c0 ≤ x * X := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlow hx0
    have y2 : x * X = A0*X - Y + 13/100*(1-σ)*X := by rw [hx]; field_simp; ring
    have y3 := mul_le_mul_of_nonneg_left hexp
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 13/100) (sub_nonneg.mpr hS))
    have y4 := (mul_le_mul_of_nonneg_right hquad hc20).trans
      (mul_le_mul_of_nonneg_left (show _ ≤ M * joint A (mark S m) pairRatio * c0/2 by linarith only [hc2]) hK)
    have y5 : 0 ≤ (13/100 * Real.exp (r*M)) *
        ((∑ i ∈ A, mark S m i * max (1 - W {i}/c0/U) 0) * c0) := by positivity
    rw [hκ']
    linarith
  have res := Pair.close (s := A) (t := fun i => W {i}/c0) (D := E) (κ := κ') (γ := γ) hr hU hUM
    (fun i _ => hu0 i) hS (fun i hi => by
      have a1 := hquot ∅ (empty_subset _) i hi (notMem_empty _)
      rw [insert_empty_eq] at a1
      exact (div_le_iff₀ hW00).mpr a1) (fun i _ => hEb i) B.h_nonneg hxh hgap B.γ_ge B.γ_nonneg
      B.γ_le hq hQ hQfull le_rfl key
  exact res.trans (add_le_add (mul_le_mul_of_nonneg_left hsm B.γ_nonneg)
    (mul_le_mul_of_nonneg_left hpm hq))

end Weight.Pair

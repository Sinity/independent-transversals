import Weight.PairStep

/-! # Summing the propagated errors

Weight.errs and Weight.occ_loss with the new Step and err_step.
The column sum inequality and conversion to occupancies are unchanged.
-/

open Finset Function FreeLabel NTCoeff Neutral
open scoped Classical
namespace Weight.Pair

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {μ : (Σ r, L r) → ℝ}

theorem errs {r b M h γ v : ℝ} (B : Base r b M h γ) {q V H : ℕ → ℝ} (hH0 : ∀ n, 0 ≤ H n)
    (hH : ∀ n, 2 ≤ n → (1-r) - b + del r n ≤ H n) (hq : ∀ n, 0 ≤ q n)
    (C1 : Step r M h γ 1 0 (q 1)) (C : ∀ n, 2 ≤ n → Step r M h γ n (H n) (q n))
    (hV1 : q 1 ≤ V 2)
    (hV : ∀ n, 2 ≤ n → 2*γ*V n + q n ≤ V (n+1) ∨ γ*(V n + H n) + q n ≤ V (n+1)) (hv : ∀ n, 2 ≤ n → V n ≤ v)
    (hv0 : 0 ≤ v) (hone : 13/100 ≤ (1-r)*(r - del r 1)) (h13 : 13/100 ≤ r) (hμ : Partial G μ) (n : ℕ) :
    ∃ e : (Σ r, L r) → ℝ, (∀ w, 0 ≤ e w ∧ e w ≤ H n) ∧ (∀ A : Finset R, #A = n → Err G μ r e A) ∧
      ∑ y, μ y * e y ≤ v * defect G μ := by
  have hS : 0 ≤ defect G μ := defect_nonneg hμ
  have hr := B.pos
  have h1 := B.lt
  have hs : 0 < r/(1-r) := div_pos hr (by linarith)
  have pos0 {S D : Set (Σ r, L r)} {A : Finset R} : 0 < FreeLabel.count G (off S (off D μ))
      (vac (r/(1-r)) (off D μ)) A :=
    count_pos (partial_off (partial_off hμ D) S).nonneg (vac_pos hs (partial_off hμ D).rows) A
  match n with
  | 0 =>
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, hH0 _⟩, fun A hA y D => ?_, by simpa using mul_nonneg hv0 hS⟩
    obtain rfl := card_eq_zero.mp hA
    simp [room, spare, FreeLabel.count_empty]
    linarith
  | 1 =>
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, hH0 _⟩, fun A hA y D => ?_, by simpa using mul_nonneg hv0 hS⟩
    obtain ⟨i, rfl⟩ := card_eq_one.mp hA
    have hp := partial_off hμ D
    have hl : ∑ i ∈ {i}, mark (nbr G y) (off D μ) i ≤ 1 := load_part_le hp {i} y
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (count_pos hp.nonneg (vac_pos hs hp.rows) _).le)
      (up_single hr h1 i G _ hp (nbr G y) hl)
    have := mul_le_mul_of_nonneg_right hone (sub_nonneg.mpr hl)
    simp only [card_singleton] at *
    linarith
  | n+2 =>
    have key : ∀ k, 2 ≤ k → ∃ e : (Σ r, L r) → ℝ, (∀ w, 0 ≤ e w ∧ e w ≤ H k) ∧
        (∀ A : Finset R, #A = k → Err G μ r e A) ∧ ∑ y, μ y * e y ≤ V k * defect G μ := by
      have next_le (e : (Σ r, L r) → ℝ) {q' : ℝ} (hq' : 0 ≤ q') (h' : ℝ) :
          ∑ y, μ y * next G μ e h' γ q' y ≤ γ * (∑ y, μ y * ∑ i, mark (nbr G y) μ i *
            err (off (nbr G y) μ) e i) + q' * defect G μ := by
        calc _ ≤ ∑ y, μ y * (γ * ∑ i, mark (nbr G y) μ i * err (off (nbr G y) μ) e i +
              q' * pairs univ (mark (nbr G y) μ)) := sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (min_le_right _ _) (hμ.nonneg y)
          _ = γ * ∑ y, μ y * ∑ i, mark (nbr G y) μ i * err (off (nbr G y) μ) e i + q' * splitMass G μ := by
              rw [splitMass, mul_sum, mul_sum, ← sum_add_distrib]
              exact sum_congr rfl fun y _ => by ring
          _ ≤ _ := by
              have := mul_nonneg hq' (spareMass_nonneg hμ)
              unfold defect
              linarith
      have next_bd {e : (Σ r, L r) → ℝ} (he : ∀ v, 0 ≤ e v) {q' : ℝ} (hq : 0 ≤ q') {h' : ℝ} (hh' : 0 ≤ h')
          (w : Σ r, L r) : 0 ≤ next G μ e h' γ q' w ∧ next G μ e h' γ q' w ≤ h' := by
        refine ⟨le_min hh' (add_nonneg (mul_nonneg B.γ_nonneg (sum_nonneg fun i _ =>
          mul_nonneg (mark_nonneg hμ.nonneg _ _) (sum_nonneg fun a _ =>
            mul_nonneg (off_nonneg hμ.nonneg _ _) (he _))))
          (mul_nonneg hq (pairs_nonneg (mark_nonneg hμ.nonneg _)))), min_le_left _ _⟩
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        refine ⟨next G μ (fun _ => 0) (H 2) γ (q 1), next_bd (fun _ => le_rfl) (hq 1) (hH0 2), fun A hA => ?_, ?_⟩
        · refine err_step B C1 (hH 2 le_rfl) hμ le_rfl (fun _ => ⟨le_rfl, le_rfl⟩) (hq 1) (fun A hA y D => ?_) hA
          obtain ⟨i, rfl⟩ := card_eq_one.mp hA
          have hp := partial_off hμ D
          have hl : ∑ i ∈ {i}, mark (nbr G y) (off D μ) i ≤ 1 := load_part_le hp {i} y
          refine le_trans (mul_le_mul_of_nonneg_right ?_
            (count_pos hp.nonneg (vac_pos hs hp.rows) _).le) (up_single hr h1 i G _ hp (nbr G y) hl)
          have := mul_le_mul_of_nonneg_right hone (sub_nonneg.mpr hl)
          simp only [card_singleton] at *
          linarith
        · refine (next_le _ (hq 1) _).trans ?_
          simp only [err, mul_zero, sum_const_zero, zero_add]
          exact mul_le_mul_of_nonneg_right hV1 hS
      | succ k hk ih =>
        obtain ⟨e, he, hE, hsum⟩ := ih
        refine ⟨next G μ e (H (k+1)) γ (q k), next_bd (fun v => (he v).1) (hq k) (hH0 _),
          fun A hA => err_step B (C k hk) (hH (k+1) (by omega)) hμ (hH0 k) he (hq k) hE hA, ?_⟩
        refine (next_le e (hq k) _).trans ?_
        rcases hV k hk with h2 | h2
        · have b1 := mul_le_mul_of_nonneg_left ((sum_marks_off hμ fun v => (he v).1).trans
            (mul_le_mul_of_nonneg_left hsum zero_le_two)) B.γ_nonneg
          have := mul_le_mul_of_nonneg_right h2 hS
          linarith
        · have b1 := mul_le_mul_of_nonneg_left ((sum_marks_defect hμ (fun v => (he v).1)
            fun v => (he v).2).trans (add_le_add_left hsum _)) B.γ_nonneg
          have := mul_le_mul_of_nonneg_right h2 hS
          linarith
    obtain ⟨e, a1, a2, a3⟩ := key (n+2) (by omega)
    exact ⟨e, a1, a2, a3.trans (mul_le_mul_of_nonneg_right (hv _ (by omega)) hS)⟩

theorem occ_loss {r b M h γ v t : ℝ} (B : Base r b M h γ) {q V H : ℕ → ℝ} (hH0 : ∀ n, 0 ≤ H n)
    (hH : ∀ n, 2 ≤ n → (1-r) - b + del r n ≤ H n) (hq : ∀ n, 0 ≤ q n)
    (C1 : Step r M h γ 1 0 (q 1)) (C : ∀ n, 2 ≤ n → Step r M h γ n (H n) (q n))
    (hV1 : q 1 ≤ V 2)
    (hV : ∀ n, 2 ≤ n → 2*γ*V n + q n ≤ V (n+1) ∨ γ*(V n + H n) + q n ≤ V (n+1)) (hv : ∀ n, 2 ≤ n → V n ≤ v)
    (hv0 : 0 ≤ v) (hone : 13/100 ≤ (1-r)*(r - del r 1)) (h13 : 13/100 ≤ r) (hG : IsSystem G μ)
    (hR : 3 ≤ Fintype.card R) (hrt : t = r/(1-r)^2) :
    -(1/t * (M/(1/r - r)) * (v * defect G μ)) ≤
      ∑ i, (occupancy G μ t i - ringOcc (Fintype.card R) t) := by
  have hμ := isSystem_partial hG
  have hr := B.pos
  have h1 := B.lt
  have ht : 0 < t := by rw [hrt]; exact div_pos hr (pow_pos (by linarith) 2)
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card R = n+1 := ⟨Fintype.card R - 1, by omega⟩
  obtain ⟨e, he, hE, hsum⟩ := errs B hH0 hH hq C1 C hV1 hV hv hv0 hone h13 hμ n
  have hvac := vac_full hG hr h1 hrt
  have hC0 : 0 < 1/r - r := by
    have : 1 < 1/r := by rw [lt_div_iff₀ hr]; linarith
    linarith
  have row (i : R) : -(1/t * (M/(1/r - r)) * err μ e i) ≤
      occupancy G μ t i - ringOcc (Fintype.card R) t := by
    have hcard : #((univ : Finset R).erase i) = n := by
      rw [card_erase_of_mem (mem_univ i), card_univ, hn]; rfl
    have hoff : off ∅ μ = μ := by funext v; simp [off]
    have low := err_low (e := e) (η := 13/100) hr h1 (mem_univ i) hμ (fun a => by
      have := hE _ hcard ⟨i, a⟩ ∅
      rwa [hoff] at this)
    obtain ⟨r1, r2⟩ := full_room hG i (card_pos.mp (by rw [hcard]; omega))
    have hquot := crude_quot B.crude (mem_univ i) hμ (vac_ge hr h1 B.le hμ)
    rw [hcard, show mass μ i = 2 from hG.rows i] at low
    rw [hvac] at low hquot
    have hK := count_pos (G := G) hG.nonneg (fun _ : R => one_div_pos.mpr ht) (univ.erase i)
    have hT := count_pos (G := G) hG.nonneg (fun _ : R => one_div_pos.mpr ht) univ
    rw [occupancy_eq hG.nonneg ht, hn, ringOcc_eq ht hr h1 hrt]
    set K := FreeLabel.count G μ (fun _ => 1/t) (univ.erase i)
    set T := FreeLabel.count G μ (fun _ => 1/t) univ
    have hd := del_pos hr n
    have hdn : del r n ≤ 13/100 := by
      linarith [B.half, del_anti hr h1.le (show 2 ≤ n by omega), del_pos hr 2]
    have hE0 := (err_le hμ.nonneg hμ.rows (hH0 n) he i).1
    set E := err μ e i
    have low2 : (1/r - r + 2*del r n - E) * K ≤ T := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hK.le) low
      have g1 := mul_le_mul_of_nonneg_left r1 hd.le
      have g2 := mul_le_mul_of_nonneg_right hdn (sub_nonneg.mpr r2)
      linarith
    have hB : 0 < 1/r - r + 2*del r n := by linarith
    have q1 : K/T ≤ 1/(1/r - r + 2*del r n) + M/(1/r - r) * E := by
      have a1 : K/T ≤ M := (div_le_iff₀ hT).mpr hquot
      have a2 : (1/r - r + 2*del r n) * (K/T) ≤ 1 + E * M := by
        have : (1/r - r + 2*del r n) * (K/T) - E*(K/T) ≤ 1 := by
          rw [← sub_mul, mul_div_assoc', div_le_one hT]; exact low2
        have := mul_le_mul_of_nonneg_left a1 hE0
        linarith
      have a3 : K/T ≤ (1 + E*M)/(1/r - r + 2*del r n) := by
        rw [le_div_iff₀ hB]; linarith
      refine a3.trans ?_
      rw [add_div]
      have : E*M/(1/r - r + 2*del r n) ≤ E*M/(1/r-r) :=
        div_le_div_of_nonneg_left (mul_nonneg hE0 B.crude.M_pos.le) hC0 (by linarith)
      refine (add_le_add_right this _).trans (le_of_eq ?_)
      ring
    have := mul_le_mul_of_nonneg_left q1 (one_div_pos.mpr ht).le
    rw [mul_div_assoc]
    linarith
  refine le_trans ?_ (sum_le_sum fun i _ => row i)
  have hs : ∑ i, err μ e i = ∑ y, μ y * e y := by rw [Fintype.sum_sigma]; rfl
  rw [sum_neg_distrib, ← mul_sum, hs, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left hsum (by have := B.crude.M_pos; positivity)

end Weight.Pair

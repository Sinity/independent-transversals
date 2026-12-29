import Weight.SharpGainSplit
import Weight.SharpGainRestore

/-!
# Avoidance and occupancy with two charges

The estimate at a row has a spare term and two split terms. The latter
count the two-edge paths from the centre and from one end. The row argument
refines `Weight.occ_of` by using the common capacity bound before summing.
-/

open Finset FreeLabel Neutral
open scoped Classical

namespace Weight.Sharp

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ r, L r)} {μ : (Σ r, L r) → ℝ}

theorem avoid_both {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) (h : Partial G μ)
    (y : Σ r, L r) {n : ℕ} (hA : #((univ : Finset R).erase y.1) = n+1) (hn1 : 1 ≤ n) :
    ((1-r) + del r #((univ : Finset R).erase y.1) * room G μ (univ.erase y.1) +
      del r #((univ : Finset R).erase y.1) * (1 - ∑ i ∈ univ.erase y.1, mark (nbr G y) μ i) +
      (spare r * (1 - ∑ i ∈ univ.erase y.1, mark (nbr G y) μ i) +
        (centre r * pairs (univ.erase y.1) (mark (nbr G y) μ) + tip r * ends G μ y))) *
      FreeLabel.count G μ (vac (r/(1-r)) μ) (univ.erase y.1) ≤
      FreeLabel.count G (off (nbr G y) μ) (vac (r/(1-r)) μ) (univ.erase y.1) := by
  have ha : 0 < 1-r := by linarith
  have hs : 0 < r/(1-r) := by positivity
  have hz (k : R) : 0 ≤ vac (r/(1-r)) μ k := (vac_pos hs h.rows k).le
  set A := (univ : Finset R).erase y.1
  have sp := avoid_split hr h2 hA hn1 (partial_strip_same h (nbr G y))
    (nbr G y) (load_part_le h A y)
  rw [count_strip_off] at sp
  refine le_trans ?_ sp
  have res := restore_ends hr h2 h y
  set X := FreeLabel.count G μ (vac (r/(1-r)) μ) A
  set Y := FreeLabel.count (strip G (nbr G y)) μ (vac (r/(1-r)) μ) A
  have hX0 : 0 ≤ X := count_nonneg' h.nonneg hz A
  have hXY : X ≤ Y := count_le_strip h.nonneg hz _
  have hd := (del_pos hr #A).le
  have hrs := room_strip h (nbr G y) A
  have hr0 : 0 ≤ room G μ A := (room_bounds (G := G) h.rows A).1
  have hP := mul_nonneg (centre_pos hr h2).le (pairs_nonneg (A := A) (mark_nonneg h.nonneg (nbr G y)))
  have hs2 := mul_nonneg (add_nonneg hd (spare_pos hr h2).le) (sub_nonneg.mpr (load_part_le h A y))
  have h3 : tip r * ends G μ y * X ≤ (1-r) * (Y-X) := by
    unfold tip
    linarith only [mul_le_mul_of_nonneg_left res ha.le]
  have h4 := mul_nonneg (add_nonneg (add_nonneg (mul_nonneg hd hr0) hs2) hP) (sub_nonneg.mpr hXY)
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs hd) (hX0.trans hXY)
  linarith only [h3,h4,h5]

theorem occupancy_of {r t η p : ℝ} {u v : (Σ r, L r) → ℝ}
    (hr : 0 < r) (h2 : r ≤ 1/2) (hG : IsSystem G μ)
    (hR : 3 ≤ Fintype.card R) (hrt : t = r/(1-r)^2) (hη : 0 ≤ η) (hp : 0 < p)
    (hu : ∀ w, 0 ≤ u w) (hv : ∀ w, 0 ≤ v w) (hc : ∀ w, v w ≤ p*(1-u w))
    (av : ∀ i a, ((1-r) + del r #((univ : Finset R).erase i) * room G μ (univ.erase i) +
      del r #((univ : Finset R).erase i) * (1 - ∑ k ∈ univ.erase i, mark (nbr G ⟨i,a⟩) μ k) +
      (η * u ⟨i,a⟩ + v ⟨i,a⟩)) * FreeLabel.count G μ (vac (r/(1-r)) μ) (univ.erase i) ≤
        FreeLabel.count G (off (nbr G ⟨i,a⟩) μ) (vac (r/(1-r)) μ) (univ.erase i)) :
    1/t * (η / (base r*(base r + 2*η)) * (∑ w, μ w * u w) +
      1 / (base r*(base r + 2*p)) * (∑ w, μ w * v w)) ≤
      ∑ i, (occupancy G μ t i - ringOcc (Fintype.card R) t) := by
  let e (w) := η * u w + v w
  have hμ := isSystem_partial hG
  have h1 : r < 1 := by linarith
  have ht : 0 < t := by rw [hrt]; exact div_pos hr (pow_pos (by linarith) 2)
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card R = n+1 := ⟨Fintype.card R - 1, by omega⟩
  have hvac := vac_full hG hr h1 hrt
  have hC0 : 0 < 1/r - r := by
    have : 1 < 1/r := by rw [lt_div_iff₀ hr]; linarith
    linarith
  set B := base r with hB
  have hB0 : 0 < B := base_pos hr h2
  have hB2 : B = 1/r - r + 2*del r 2 := by rw [hB, base, del_two hr]; rfl
  have row (i : R) : 1/t * (η / (B*(B + 2*η)) * (∑ a, μ ⟨i,a⟩ * u ⟨i,a⟩) +
      1 / (B*(B + 2*p)) * (∑ a, μ ⟨i,a⟩ * v ⟨i,a⟩)) ≤
      occupancy G μ t i - ringOcc (Fintype.card R) t := by
    have hcard : #((univ : Finset R).erase i) = n := by
      rw [card_erase_of_mem (mem_univ i), card_univ, hn]; rfl
    have low := err_low (e := fun y => -e y) (η := del r n) hr h1 (mem_univ i) hμ (fun a => by
      have := av i a
      rw [hcard] at this ⊢
      rw [sub_neg_eq_add]
      exact this)
    obtain ⟨r1, -⟩ := full_room hG i (card_pos.mp (by rw [hcard]; omega))
    rw [hcard, show mass μ i = 2 from hG.rows i] at low
    rw [hvac] at low
    have hK := count_pos (G := G) hG.nonneg (fun _ : R => one_div_pos.mpr ht) (univ.erase i)
    have hT := count_pos (G := G) hG.nonneg (fun _ : R => one_div_pos.mpr ht) univ
    rw [occupancy_eq hG.nonneg ht, hn, ringOcc_eq ht hr h1 hrt]
    set K := FreeLabel.count G μ (fun _ => 1/t) (univ.erase i)
    set T := FreeLabel.count G μ (fun _ => 1/t) univ
    have hd := del_pos hr n
    have hdn : del r n ≤ del r 2 := del_anti hr h1.le (by omega)
    set x := ∑ a, μ ⟨i,a⟩ * u ⟨i,a⟩ with hx
    set y := ∑ a, μ ⟨i,a⟩ * v ⟨i,a⟩ with hy
    let s := η*x + y
    have hE : err μ (fun w => -e w) i = -s := by
      rw [err, show s = η*x+y from rfl, hx, hy, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      unfold e
      ring
    rw [hE] at low
    have hx0 : 0 ≤ x := sum_nonneg fun a _ => mul_nonneg (hμ.nonneg _) (hu _)
    have hy0 : 0 ≤ y := sum_nonneg fun a _ => mul_nonneg (hμ.nonneg _) (hv _)
    have hs0 : 0 ≤ s := add_nonneg (mul_nonneg hη hx0) hy0
    have hcap : y ≤ p*(2-x) := by
      rw [hy, hx, ← hG.rows i, ← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun a _ => ?_
      exact (mul_le_mul_of_nonneg_left (hc ⟨i,a⟩) (hμ.nonneg ⟨i,a⟩)).trans (le_of_eq (by ring))
    set Bn := 1/r - r + 2*del r n with hBn
    have hBn0 : 0 < Bn := by positivity
    have hBB : Bn ≤ B := by linarith
    have low2 : (Bn + s) * K ≤ T := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hK.le) low
      have g1 := mul_le_mul_of_nonneg_left r1 hd.le
      linarith
    have q1 : K/T ≤ 1/(Bn + s) := by
      rw [div_le_div_iff₀ hT (by positivity)]; linarith
    have q2 : η/(B*(B+2*η))*x + 1/(B*(B+2*p))*y ≤ 1/Bn - 1/(Bn+s) := by
      calc
        _ = (η*x/(B+2*η) + y/(B+2*p))/B := by field_simp
        _ ≤ (s/(B+s))/B := div_le_div_of_nonneg_right (row_fraction hB0 hη hp hx0 hy0 hcap) hB0.le
        _ = s/(B*(B+s)) := by rw [div_div, mul_comm (B+s)]
        _ ≤ s/(Bn*(Bn+s)) := div_le_div_of_nonneg_left hs0 (by positivity)
          (mul_le_mul hBB (by linarith) (by positivity) hB0.le)
        _ = _ := by field_simp; ring
    have hh := mul_le_mul_of_nonneg_left (q2.trans (sub_le_sub_left q1 _)) (one_div_pos.mpr ht).le
    rw [mul_div_assoc]
    linarith
  rw [Fintype.sum_sigma, Fintype.sum_sigma, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i _ => row i

/-- The two separate rates at the occupancy level. -/
theorem occ_gain {r t : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) (hG : IsSystem G μ)
    (hR : 3 ≤ Fintype.card R) (hrt : t = r/(1-r)^2) :
    1/t * (spare r / (base r * (base r + 2*spare r)) * spareMass G μ +
      combined r / (base r * (base r + 2*combined r)) * splitMass G μ) ≤
      ∑ i, (occupancy G μ t i - ringOcc (Fintype.card R) t) := by
  have hm := isSystem_partial hG
  have g1 := (centre_pos hr h2).le
  have g2 := (tip_pos hr h2).le
  have hu (y : Σ r, L r) := mark_nonneg hm.nonneg (nbr G y)
  have hz (y : Σ r, L r) : mark (nbr G y) μ y.1 = 0 := sum_eq_zero fun b _ => ite_eq_right fun h => h.1 rfl
  have hse (y : Σ r, L r) : ∑ i ∈ univ.erase y.1, mark (nbr G y) μ i = ∑ i, mark (nbr G y) μ i := by
    rw [← sum_erase_add univ _ (mem_univ y.1), hz, add_zero]
  have hpe (y : Σ r, L r) : pairs (univ.erase y.1) (mark (nbr G y) μ) = pairs univ (mark (nbr G y) μ) := by
    unfold pairs
    rw [← sum_erase_add univ _ (mem_univ y.1), hz, zero_mul, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rcases eq_or_ne k y.1 with rfl | hk
    · rw [hz, zero_mul, zero_mul]
    rw [erase_right_comm, ← sum_erase_add (univ.erase k) _ (mem_erase.mpr ⟨hk.symm, mem_univ y.1⟩), hz,
      add_zero]
  have hl (y : Σ r, L r) := load_part_le hm univ y
  have hp1 (y : Σ r, L r) : pairs univ (mark (nbr G y) μ) ≤ ∑ i, mark (nbr G y) μ i := by
    refine sum_le_sum fun k _ => mul_le_of_le_one_right (hu y k) ?_
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset k univ) fun j _ _ => hu y j).trans (hl y)
  have hp2 (y : Σ r, L r) : ends G μ y ≤ ∑ i, mark (nbr G y) μ i := by
    have c (u v : Σ r, L r) : 0 ≤ conflict G u v := by unfold conflict; split_ifs <;> norm_num
    rw [mark_nbr]
    refine sum_le_sum fun x _ => mul_le_of_le_one_right (mul_nonneg (c _ _) (hm.nonneg _)) ?_
    refine le_trans (sum_le_sum fun u _ => ?_) (hm.load x)
    split_ifs; exacts [le_rfl, mul_nonneg (c _ _) (hm.nonneg _)]
  have res := occupancy_of (u := fun y => 1 - ∑ i, mark (nbr G y) μ i)
    (v := fun y => centre r * pairs univ (mark (nbr G y) μ) + tip r * ends G μ y)
    hr h2 hG hR hrt (spare_pos hr h2).le (combined_pos hr h2)
    (fun y => sub_nonneg.mpr (hl y))
    (fun y => add_nonneg (mul_nonneg g1 (pairs_nonneg (hu y))) (mul_nonneg g2 (ends_nonneg hm.nonneg y)))
    (fun y => by
      rw [sub_sub_cancel, combined, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hp1 y) g1) (mul_le_mul_of_nonneg_left (hp2 y) g2))
    (fun i a => by
      have hc : #((univ : Finset R).erase i) = (Fintype.card R - 2) + 1 := by
        rw [card_erase_of_mem (mem_univ i), card_univ]; omega
      have hh := avoid_both hr h2 hm ⟨i,a⟩ hc (by omega)
      rw [hpe] at hh
      have he := hse ⟨i,a⟩
      simp only at hh he ⊢
      rw [he] at hh ⊢
      exact hh)
  have he : ∑ y, μ y * (centre r * pairs univ (mark (nbr G y) μ) + tip r * ends G μ y) =
      combined r * splitMass G μ := by
    have hc : centre r * splitMass G μ = ∑ y, μ y * (centre r * pairs univ (mark (nbr G y) μ)) := by
      rw [splitMass, mul_sum]; exact sum_congr rfl fun y _ => by ring
    have ht : tip r * splitMass G μ = ∑ y, μ y * (tip r * ends G μ y) := by
      rw [← sum_ends, mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [combined, add_mul, hc, ht, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => mul_add _ _ _
  rw [he] at res
  refine le_trans (le_of_eq ?_) res
  unfold spareMass
  ring

end Weight.Sharp

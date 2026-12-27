import Activity.Main
import Activity.Newton

/-!
# The bound when every label meets at most `q` rows

The scalar condition is `ratio q r ^ q ≤ 1 + r`. For `q = 1` it always holds.
-/

open Finset NTSign NTCoeff
open scoped Classical
namespace Neutral

/-! ### Signs of the binomial prefixes -/

theorem bin_step {r : ℝ} (hr : 0 < r) {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    ((j:ℝ)+1) * bin q r (j+1) ≤ x r * bin q r j := by
  have hx := x_pos hr
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hc : (q.choose (j+1) : ℝ) * ((j:ℝ)+1) = (q.choose j : ℝ) * ((q-j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq q j
  have hsub : ((q-j : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q j
  have hb : 0 ≤ bin q r j := by unfold bin; positivity
  calc ((j:ℝ)+1) * bin q r (j+1) = ((q.choose (j+1) : ℝ) * ((j:ℝ)+1)) * (x r/q)^(j+1) := by
        unfold bin; ring
    _ = ((q-j : ℕ) : ℝ) * ((x r / q) * bin q r j) := by rw [hc]; unfold bin; ring
    _ ≤ q * ((x r / q) * bin q r j) := mul_le_mul_of_nonneg_right hsub (by positivity)
    _ = _ := by field_simp

theorem bin_head {r : ℝ} (hr : 0 < r) {q : ℕ} (hq : 1 ≤ q) :
    ∑ j ∈ range 2, bin q r j * bracket r j = 0 := by
  have hq0 : (q:ℝ) ≠ 0 := by positivity
  have : (1 + 2*r) ≠ 0 := by positivity
  simp only [sum_range_succ, sum_range_zero, bin, bracket, x, Nat.choose_zero_right,
    Nat.choose_one_right]
  norm_num
  field_simp
  ring

theorem bin_total (r : ℝ) (q : ℕ) : ∑ j ∈ range (q+1), bin q r j * bracket r j =
    (1 + r * x r / q)^q - (1+r) * (1 - x r / q)^q := by
  rw [show 1 + r * x r / q = x r / q * r + 1 by ring,
    show 1 - x r / q = x r / q * (-1) + 1 by ring, add_pow, add_pow, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold bin bracket
  rw [mul_pow, mul_pow]
  ring

/-- Equation (1) for the cap `q`. -/
def CapCondition (q : ℕ) (r : ℝ) : Prop := NTUpper.ratio q r ^ q ≤ 1 + r

theorem one_sub_pos {r : ℝ} (hr : 0 < r) {q : ℕ} (hq : 1 ≤ q) : 0 < 1 - x r / q := by
  have hq0 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have : x r < 1 := by unfold x; rw [div_lt_one (by positivity)]; linarith
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

theorem bin_total_nonpos_iff {r : ℝ} (hr : 0 < r) {q : ℕ} (hq : 1 ≤ q) :
    ∑ j ∈ range (q+1), bin q r j * bracket r j ≤ 0 ↔ CapCondition q r := by
  have h := one_sub_pos hr hq
  rw [bin_total, sub_nonpos, CapCondition, NTUpper.ratio, div_pow, div_le_iff₀ (pow_pos (by
    exact h) q)]
  rfl

theorem bin_prefix {r : ℝ} (hr : 0 < r) {q : ℕ} (hc : CapCondition q r) {k : ℕ} (hk : 2 ≤ k)
    (hkq : k ≤ q) : ∑ j ∈ Icc 2 k, bin q r j * bracket r j ≤ 0 := by
  have hq : 1 ≤ q := by omega
  have hb (j : ℕ) : 0 ≤ bin q r j := by
    have := x_pos hr
    unfold bin; positivity
  rcases le_total r 1 with h | h
  · exact (strict hr h hk (bin_factors hr hkq)).le
  rcases le_total r (5/4) with h' | h'
  · refine (prefix_middle_of h h' hb ?_ (fun j _ => bin_step hr hq j) hk).le
    exact (bin_factors hr le_rfl).pos 2 le_rfl (hk.trans hkq)
  have hs := (bin_total_nonpos_iff hr hq).mpr hc
  rw [← sum_range_add_sum_Ico _ (show 2 ≤ q+1 by omega), bin_head hr hq, zero_add,
    Ico_add_one_right_eq_Icc] at hs
  refine le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hkq) fun j hj hj' => ?_) hs
  rw [mem_Icc] at hj hj'
  exact mul_nonneg (hb j) (bracket_pos h' (by omega)).le

/-! ### The polynomial step -/

theorem poly_support {ι : Type*} [DecidableEq ι] {s : Finset ι} {u : ι → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) (W : Finset ι → ℝ) (t : ℝ) :
    poly s u W t = poly (s.filter fun i => 0 < u i) u W t := by
  refine (sum_subset (powerset_mono.mpr (filter_subset _ _)) fun B hB hB' => ?_).symm
  rw [mem_powerset] at hB hB'
  obtain ⟨i, hi, hi'⟩ := not_subset.mp hB'
  have : u i = 0 := by
    rw [mem_filter, not_and, not_lt] at hi'
    exact le_antisymm (hi' (hB hi)) (hu i (hB hi))
  rw [prod_eq_zero hi (by rw [this, mul_zero]), zero_mul]

theorem poly_cap {ι : Type*} [DecidableEq ι] {s : Finset ι} {u : ι → ℝ} {W : Finset ι → ℝ}
    {r : ℝ} {q : ℕ} (hr : 0 < r) (hq : 1 ≤ q) (hc : CapCondition q r)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hcard : #(s.filter fun i => 0 < u i) ≤ q)
    (hm : ∑ i ∈ s, u i ≤ 1) (hw : ∀ A ⊆ s, 0 ≤ W A)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ rate r * W A) :
    poly s u W (1 - 1/(1+r)) ≤ (1+r) * poly s u W (-(1/(1+r))) := by
  rw [poly_support hu, poly_support hu]
  set s' := s.filter fun i => 0 < u i
  have hs' : s' ⊆ s := filter_subset _ _
  have hR := rate_pos hr
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have e (t : ℝ) : poly s' u W t = ∑ j ∈ range (q+1), coeff s' u W j * t^j := by
    rw [poly, sum_powerset]
    trans ∑ j ∈ range (#s' + 1), coeff s' u W j * t^j
    · refine sum_congr rfl fun j _ => ?_
      rw [coeff, sum_mul]
      refine sum_congr rfl fun B hB => ?_
      rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hB).2]
      ring
    · refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
      rw [coeff_of_card_lt s' u W (by simpa using hj), zero_mul]
  have hw' : ∀ A ⊆ s', 0 ≤ W A := fun A hA => hw A (hA.trans hs')
  have h := NTAbel.of_coeff (q := q) (r := r) (c := coeff s' u W) hq hr
    (fun k hk hkq => bin_prefix hr hc hk hkq) (fun j hj => ?_)
    (coeff_nonneg (fun i hi => hu i (hs' hi)) hw' q)
  · rw [e, e]
    simpa only [NTAbel.F, NTAbel.v, NTAbel.a, zero_sub] using h
  · have hcon := capped_contraction hcard (fun i hi => (mem_filter.mp hi).2)
      ((sum_le_sum_of_subset_of_nonneg hs' fun i hi _ => hu i hi).trans hm) hw' hR
      (fun A hA i hi => hd A (hA.trans hs') i (hs' hi)) hj
    have c1 : 0 < (q.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj.le
    have c2 : 0 < (q.choose (j+1) : ℝ) := by exact_mod_cast Nat.choose_pos hj
    have hch : (q.choose (j+1) : ℝ) * ((j:ℝ)+1) = (q.choose j : ℝ) * ((q:ℝ) - j) := by
      have := Nat.choose_succ_right_eq q j
      rw [← Nat.cast_sub hj.le]
      exact_mod_cast this
    have hL : NTAbel.L r = rate r := rfl
    unfold NTAbel.D
    rw [hL, div_le_div_iff₀ (by positivity) (by positivity)]
    have hj1 : 0 < (j:ℝ)+1 := by positivity
    refine le_of_mul_le_mul_left ?_ (mul_pos hj1 hq0)
    have hp : 0 ≤ (q.choose j : ℝ) * (rate r / q)^j := by positivity
    have := mul_le_mul_of_nonneg_right hcon hp
    calc _ = (q:ℝ) * (((j:ℝ)+1) * coeff s' u W (j+1)) * ((q.choose j : ℝ) * (rate r / q)^j) := by
          ring
      _ ≤ _ := this
      _ = ((q.choose j : ℝ) * ((q:ℝ) - j)) * (rate r * coeff s' u W j * (rate r / q)^j) := by ring
      _ = _ := by
          rw [← hch, pow_succ]
          field_simp

/-! ### Systems -/

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]

/-- One-row deletion from pointwise avoidance of the neighbourhoods. -/
theorem deletion_le {t : ℝ} (ht : 0 < t) {C : Finset R} {i : R} (hi : i ∈ C)
    {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} (h : Partial G m)
    (hav : ∀ a, FreeLabel.count G m (vac t m) (C.erase i) ≤
      (1+t) * FreeLabel.count G (off (nbr G ⟨i, a⟩) m) (vac t m) (C.erase i)) :
    FreeLabel.count G m (vac t m) (C.erase i) ≤ rate t * FreeLabel.count G m (vac t m) C := by
  have hv : 0 < 1+t := by linarith
  have hR := rate_pos ht
  set K := FreeLabel.count G m (vac t m) (C.erase i)
  have hid : rate t * (vac t m i * K + ∑ a, m ⟨i, a⟩ * (1/(1+t) * K)) = K := by
    rw [← sum_mul]
    have := rate_inv ht
    unfold vac mass
    linear_combination K * this
  rw [count_row hi]
  calc K = _ := hid.symm
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (add_le_add_right (sum_le_sum fun a _ => ?_) _) hR.le
      refine mul_le_mul_of_nonneg_left ?_ (h.nonneg _)
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hv, mul_comm]
      exact hav a

/-- **Neutral avoidance with a cap.** -/
theorem avoid_cap {t : ℝ} (ht : 0 < t) {q : ℕ} (hq : 1 ≤ q) (hc : CapCondition q t)
    (A : Finset R) : ∀ (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ), Partial G m →
      Capped q G m → ∀ S : Set (Σ r, L r), ∑ r, mark S m r ≤ 1 → InRows q S m →
        FreeLabel.count G m (vac t m) A ≤ (1+t) * FreeLabel.count G (off S m) (vac t m) A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    intro G m h hcap S hS hSq
    set G' := strip G S with hG'
    set m0 := off S m with hm0
    have h0 : Partial G' m0 := h.strip S
    have hcap0 : Capped q G' m0 := hcap.strip h.nonneg S
    set W : Finset R → ℝ := fun B => FreeLabel.count G' m0 (vac t m0) (A \ B) with hW
    set u : R → ℝ := mark S m with hu
    have hu0 : ∀ i, 0 ≤ u i := mark_nonneg h.nonneg S
    have hmass (r : R) : mass m0 r = mass m r - u r := mass_off S m r
    have e1 : FreeLabel.count G' m (vac t m) A = poly A u W (1 - 1/(1+t)) := by
      rw [count_isolated, poly, show (fun r => vac t m r + mark S m r) =
        fun r => vac t m0 r + (1 - 1/(1+t)) * u r from funext fun r => by
          simp only [vac, hmass]; ring]
      exact count_add G' (vac t m0) (fun r => (1 - 1/(1+t)) * u r) A m0
    have e0 : FreeLabel.count G (off S m) (vac t m) A = poly A u W (-(1/(1+t))) := by
      rw [← count_strip_off, poly, show vac t m =
        fun r => vac t m0 r + -(1/(1+t)) * u r from funext fun r => by
          simp only [vac, hmass]; ring]
      exact count_add G' (vac t m0) (fun r => -(1/(1+t)) * u r) A m0
    have hins (B : Finset R) (i : R) : A \ insert i B = (A \ B).erase i := by
      ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    have hpoly := poly_cap (s := A) (u := u) (W := W) ht hq hc (fun i _ => hu0 i)
      ((card_le_card (filter_subset_filter _ (subset_univ A))).trans hSq)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => hu0 i).trans hS)
      (fun B _ => (FreeLabel.count_pos h0.nonneg (vac_pos ht h0.rows) _).le)
      (fun B _ i hi hiB => by
        simp only [hW, hins]
        exact deletion_le ht (mem_sdiff.mpr ⟨hi, hiB⟩) h0 fun a =>
          ih _ (card_lt_card ((erase_ssubset (mem_sdiff.mpr ⟨hi, hiB⟩)).trans_subset
            sdiff_subset)) _ rfl G' m0 h0 hcap0 _
            (by rw [mark_nbr]; exact h0.load _) (hcap0 _))
    have hstrip := count_le_strip (G := G) (A := A) h.nonneg
      (fun r => (vac_pos ht h.rows r).le) S
    rw [e0]
    rw [← hG', e1] at hstrip
    exact hstrip.trans hpoly

/-- **Row occupancy with a cap.** If every label meets at most `q` rows, the bound holds under the
finite-cap condition. The value at equality is included. -/
theorem occupancy_ge_cap {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} (hG : IsSystem G m)
    {q : ℕ} (hq : 1 ≤ q) (hcap : Capped q G m) {t : ℝ} (ht : 0 < t)
    (hc : CapCondition q (par t)) (i : R) : 1 - 1/√(1+4*t) ≤ occupancy G m t i := by
  obtain ⟨hp, h1, h2, h3⟩ := par_spec ht
  have hP := isSystem_partial hG
  have hvac : vac (par t) m = fun _ => 1/t := by
    funext r
    have : mass m r = 2 := hG.rows r
    simp only [vac, h1, this, sub_self, mul_zero, add_zero]
  have h := deletion_le hp (mem_univ i) hP fun a => avoid_cap hp hq hc _ G m hP hcap _
    (by rw [mark_nbr]; exact hP.load _) (hcap _)
  rw [hvac] at h
  have hC := FreeLabel.count_pos (G := G) hG.nonneg (fun _ : R => one_div_pos.mpr ht) univ
  rw [occupancy_eq hG.nonneg ht]
  refine sub_le_sub_left ?_ _
  rw [div_le_iff₀ hC]
  calc _ ≤ 1/t * (rate (par t) * FreeLabel.count G m (fun _ => 1/t) univ) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
        rw [rate, h1, h2]
        field_simp

/-- If each label meets at most one row, there is no upper limit on the activity. -/
theorem capCondition_one {r : ℝ} (hr : 0 ≤ r) : CapCondition 1 r := by
  rw [CapCondition, pow_one, Nat.cast_one, NTUpper.cap_one hr]

end Neutral

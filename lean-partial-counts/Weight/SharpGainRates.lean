import Weight.SharpGainPoly

/-!
# Rates for unused capacity and ordered splits

In the two row denominators the added terms are twice the corresponding
charge. We keep the smaller denominator for unused capacity all the way
through the calculation.
-/

namespace Weight.Sharp

noncomputable section

def d (r : ℝ) : ℝ := r^5/W r
def base (r : ℝ) : ℝ := 1/r - r + 2*d r
def spare (r : ℝ) : ℝ := (r-d r)*((2-3*r^2)/(2-r^2)) - d r
def centre (r : ℝ) : ℝ := r^2/2 * splitPoly r
def tip (r : ℝ) : ℝ := (1-r)*(r/(1+r^2))^2 * price r
def combined (r : ℝ) : ℝ := centre r + tip r

theorem price_pos {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) : 0 < price r := by
  have ha : 0 < 1-r^2 := by nlinarith
  have he : price r = N r / (12*(1-r^2)) := by
    unfold price N
    field_simp
    ring
  rw [he]
  exact div_pos (N_pos hr h2) (by positivity)

theorem centre_pos {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) : 0 < centre r :=
  mul_pos (by positivity) (splitPoly_pos hr h2)

theorem tip_pos {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) : 0 < tip r := by
  have ha : 0 < 1-r := by linarith
  exact mul_pos (by positivity) (price_pos hr h2)

theorem combined_pos {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) : 0 < combined r :=
  add_pos (centre_pos hr h2) (tip_pos hr h2)

theorem base_pos {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) : 0 < base r := by
  have hc : 0 < 1/r - r := sub_pos.mpr ((lt_div_iff₀ hr).mpr (by nlinarith))
  unfold base d W
  positivity

theorem spare_eq {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) :
    spare r = r*E r / (W r*(2-r^2)) := by
  have ha : 0 < 2-r^2 := by nlinarith
  unfold spare d E W
  field_simp
  ring

theorem spare_pos {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) : 0 < spare r := by
  have ha : 0 < 2-r^2 := by nlinarith
  have he : 0 < E r := by
    unfold E
    have hu : r^4 ≤ (1/2)^4 := pow_le_pow_left₀ hr.le h2 4
    nlinarith [pow_pos hr 6]
  rw [spare_eq hr h2]
  unfold W
  positivity

theorem combined_eq {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) :
    combined r = r^2 * P r / M r := by
  have ha : 0 < 1-r^2 := by nlinarith
  have h1 : 0 < 1-r := by linarith
  unfold combined centre tip price P N M
  rw [show 1-r^2 = (1-r)*(1+r) by ring]
  field_simp
  ring

theorem base_eq {r : ℝ} (hr : 0 < r) : base r = (1+r^6)/(r*W r) := by
  unfold base d W
  field_simp
  ring

theorem spare_rate {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) :
    r*sparePoly r ≤ (1-r^2)/r^2 * (spare r / (base r * (base r + 2*spare r))) := by
  have hb := base_pos hr h2
  have hs := spare_pos hr h2
  have hw : 0 < W r := by unfold W; positivity
  have ha : 0 < 2-r^2 := by nlinarith
  have ht : base r + 2*spare r = H r/(r*W r*(2-r^2)) := by
    unfold base spare d H W
    field_simp
    ring
  rw [div_mul_div_comm, le_div_iff₀ (by positivity), ← sub_nonneg]
  have key : (1-r^2)*spare r - r*sparePoly r * (r^2*(base r*(base r + 2*spare r))) =
      r*((1-r^2)*W r*E r - sparePoly r*(1+r^6)*H r) / ((W r)^2*(2-r^2)) := by
    rw [ht, base_eq hr, spare_eq hr h2]
    field_simp
  rw [key]
  exact div_nonneg (mul_nonneg hr.le (spare_cert hr h2)) (by positivity)

theorem pair_rate {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) :
    r^2*pairPoly r ≤ (1-r^2)/r^2 * (combined r / (base r * (base r + 2*combined r))) := by
  have hb := base_pos hr h2
  have hp := combined_pos hr h2
  have hw : 0 < W r := by unfold W; positivity
  have hm : 0 < M r := by unfold M; positivity
  rw [div_mul_div_comm, le_div_iff₀ (by positivity), ← sub_nonneg]
  have key : (1-r^2)*combined r - r^2*pairPoly r * (r^2*(base r*(base r + 2*combined r))) =
      r^2*((1-r^2)*P r*(W r)^2 - pairPoly r*(1+r^6)*(M r*(1+r^6)+2*r^3*P r*W r)) /
        ((W r)^2*M r) := by
    rw [base_eq hr, combined_eq hr h2]
    field_simp
  rw [key]
  exact div_nonneg (mul_nonneg (sq_nonneg r) (pair_cert hr h2)) (by positivity)

end

end Weight.Sharp

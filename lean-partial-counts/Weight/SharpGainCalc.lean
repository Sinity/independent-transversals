import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two charges for the gain at small activity

Here `l` is the upper row deletion ratio, `o` and `b` are the unmarked and
marked parts of a load. An explicit cubic majorizes the minimizer of the
quadratic before imposing the constraint that the open fraction is nonnegative.
Only the linear comparison is used, so the cubic itself may change sign.
-/

namespace Weight.Sharp

noncomputable section

def slope (r : ℝ) : ℝ := 1/6 - 43/8*r + 101/4*r^2 - 25*r^3

def price (r : ℝ) : ℝ :=
  1/2 - r/(1-r^2)/3 - r/(1-r^2)/2 * slope r ^ 2

def openPrice (a l o b : ℝ) : ℝ := (a - l*b)*o - l/2*o^2

theorem slope_ge {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) :
    r + 2*(r/(1-r^2))/3 - 1/2 ≤ r/(1-r^2)*slope r := by
  have hz : 0 < 1-r^2 := by nlinarith
  have he : 0 ≤ 1-2*r := by linarith
  rw [← sub_nonneg]
  have key : r/(1-r^2)*slope r - (r + 2*(r/(1-r^2))/3 - 1/2) =
      (1-2*r)*(1-5*r/2)^2*(1+4*r)/(2*(1-r^2)) := by
    unfold slope
    field_simp
    ring
  rw [key]
  positivity

/-- The factor `o+b` clears the open fraction, even for zero load. -/
theorem price_le {r o b : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2)
    (ho : 0 ≤ o) (hb : 0 ≤ b) (hw : o+b ≤ 1) :
    price r * (o+b) ≤ openPrice (1-r) (r/(1-r^2)) o b + (1/2-r/(1-r^2)/3)*b := by
  have hz : 0 < 1-r^2 := by nlinarith
  have hs := sub_nonneg.mpr (slope_ge hr h2)
  unfold price openPrice
  set l := r/(1-r^2)
  set v := slope r
  have hl : 0 < l := by positivity
  rcases (add_nonneg ho hb).eq_or_lt with h | h
  · have : o = 0 := by linarith
    have : b = 0 := by linarith
    subst o b
    simp
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ h
  have he : 0 ≤ 1-(o+b) := sub_nonneg.mpr hw
  exact le_trans (show 0 ≤ o*(o+b)*(l*v - (r+2*l/3-1/2)) +
      l/2*(o-v*(o+b))^2 + l/2*(1-(o+b))*o*(o+2*b) by positivity) (le_of_eq (by ring))

/-- The row comparison uses separate denominators for spare load and
split mass. Here `x` is the unused load in the row, and `y` is the
sum of the two split charges. No division by `2-x` is needed. -/
theorem row_fraction {B e p x y : ℝ} (hB : 0 < B) (he : 0 ≤ e)
    (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : y ≤ p*(2-x)) :
    e*x/(B+2*e) + y/(B+2*p) ≤ (e*x+y)/(B+(e*x+y)) := by
  have hr := sub_nonneg.mpr hc
  have h1 : 0 ≤ 2*(e^2*x+p*y) - (e*x+y)^2 := by
    apply nonneg_of_mul_nonneg_left _ hp
    exact le_trans (show 0 ≤ x*y*(e-p)^2 + (p*(2-x)-y)*(x*e^2+y*p) by positivity)
      (le_of_eq (by ring))
  rw [← sub_nonneg]
  have key : (e*x+y)/(B+(e*x+y)) - (e*x/(B+2*e)+y/(B+2*p)) =
      (B*(2*(e^2*x+p*y)-(e*x+y)^2) + 2*(e*x+y)*e*(p*(2-x)-y)) /
        ((B+(e*x+y))*(B+2*e)*(B+2*p)) := by field_simp; ring
  rw [key]
  positivity

/-- Summing the tail at ratio `x/2` after the first term. -/
theorem geometric {r X c : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2)
    (ht : (1-r/(1-r^2)*r/2)*(X-c) ≤ r/(1-r^2)*r*c) :
    (2-3*r^2)*X ≤ (2-r^2)*c := by
  have hz : 0 < 1-r^2 := by nlinarith
  have hh : r/(1-r^2)*(1-r^2) = r := div_mul_cancel₀ _ hz.ne'
  have k := mul_le_mul_of_nonneg_left ht hz.le
  linarith only [k, congrArg (· * (r*X)) hh, congrArg (· * (r*c)) hh]

end

end Weight.Sharp

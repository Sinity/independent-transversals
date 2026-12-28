import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Four abscissae suffice for the row inequality of the paper (Section 5),
multiplied by 2(1+t). Here l = 2(1+t)m and J = 3l-2. -/
namespace Integral

/-- A convex function made of a line and two poles is at most zero between two such points. -/
theorem between {α β γ δ T t P Q X : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hT : 0 < T) (ht : 0 < t)
    (hP : 0 ≤ P) (hPX : P ≤ X) (hXQ : X ≤ Q)
    (h1 : α + β*P + γ/(T+P) + δ/(t+P) ≤ 0) (h2 : α + β*Q + γ/(T+Q) + δ/(t+Q) ≤ 0) :
    α + β*X + γ/(T+X) + δ/(t+X) ≤ 0 := by
  rcases eq_or_lt_of_le (hPX.trans hXQ) with e | hlt
  · obtain rfl : X = P := le_antisymm (e ▸ hXQ) hPX
    exact h1
  have pole (S : ℝ) (hS : 0 < S) :
      (Q-P)/(S+X) ≤ (Q-X)/(S+P) + (X-P)/(S+Q) := by
    have a : 0 < S+P := by linarith
    have b : 0 < S+X := by linarith
    have c : 0 < S+Q := by linarith
    have : (Q-X)/(S+P) + (X-P)/(S+Q) - (Q-P)/(S+X) =
        (Q-P)*(X-P)*(Q-X)/((S+P)*(S+Q)*(S+X)) := by
      field_simp
      ring
    have : 0 ≤ (Q-P)*(X-P)*(Q-X)/((S+P)*(S+Q)*(S+X)) := by
      apply div_nonneg (mul_nonneg (mul_nonneg _ _) _) (by positivity) <;> linarith
    linarith
  have e1 := mul_le_mul_of_nonneg_left (pole T hT) hγ
  have e2 := mul_le_mul_of_nonneg_left (pole t ht) hδ
  have f1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hXQ)
  have f2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hPX)
  have key : (Q-P) * (α + β*X + γ/(T+X) + δ/(t+X)) ≤ 0 := by
    have : (Q-P) * (α + β*X + γ/(T+X) + δ/(t+X)) =
      (Q-X)*(α + β*P + γ/(T+P) + δ/(t+P)) + (X-P)*(α + β*Q + γ/(T+Q) + δ/(t+Q))
      - (γ*((Q-X)/(T+P) + (X-P)/(T+Q)) - γ*((Q-P)/(T+X)))
      - (δ*((Q-X)/(t+P) + (X-P)/(t+Q)) - δ*((Q-P)/(t+X))) := by ring
    rw [this]
    linarith
  by_contra! hc
  linarith [mul_pos (sub_pos.mpr hlt) hc]

/-- The knot inequalities for a price p at free mass f. -/
structure Knots (t l p f : ℝ) : Prop where
  one : (2-f)*(2*l-2) + l*f ≤ p*(1-t+t*f)
  mid : (2-f)*((2*l-(3*l-2)*(1+t))*f - (2*(1+t)-(3*l-2)*(1+t)^2)*(f/(f+t))
    - 2*t*(f*(1-f)/(1+t+f))) + l*f ≤ p*((2-f)*f-(1+t)*(1-f))
  low : (2+t)*f-1 ≤ 0 →
    -((2-f)*((2*(1+t)-(3*l-2)*(1+t)^2)*(f/(f+t)))) + l*f ≤ -(p*((1+t)*(1-f)))
  high : 0 ≤ (2+t)*f-1 →
    (2-f)*((3*l-2) - 2*(1+t)*(f/(f+t))) + l*f ≤ -(p*((1+t)*(1-f)))
  cross : 0 ≤ (2+t)*f-1 → ∀ x, x = ((2+t)*f-1)/(f+t) →
    (2-f)*(2*l*x + (3*l-2)*(1-x) - 2*(1+t)*(f/(f+t)) - 2*t*(x*(1-x)/(1+t+x))) + l*f ≤
      p*((2-f)*x-(1+t)*(1-f))

theorem bump {T x : ℝ} (h : T + x ≠ 0) :
    x*(1-x)/(T+x) = -x + (1+T) - T*(1+T)/(T+x) := by
  field_simp
  ring

theorem dfrac {t x : ℝ} (h : t + x ≠ 0) : x/(x+t) = 1 - t/(t+x) := by
  rw [add_comm x t]
  field_simp
  ring

/-- The pointwise inequality on every blocked label. -/
theorem price_point {t l p f X Y V : ℝ} (ht : 0 < t) (hJ : 0 ≤ 3*l-2)
    (hJT : (3*l-2)*(1+t) ≤ 2) (hf0 : 0 ≤ f) (hf1 : f < 1) (K : Knots t l p f)
    (hX : 0 ≤ X) (hXY : X + Y ≤ 1) (hV1 : f/(f+t) ≤ V) (hV2 : X/(X+t) ≤ V)
    (hV3 : X/(1+t) + Y/(1+t)^2 ≤ V) (hY : 0 ≤ Y) :
    (2-f)*(2*l*X + (3*l-2)*Y - 2*t*(X*(1-X)/(1+t+X)) - 2*(1+t)*V) + l*f ≤
      p*((2-f)*X-(1+t)*(1-f)) := by
  have hT : 0 < 1+t := by linarith
  have hb : 0 < 2-f := by linarith
  have hft : 0 < f+t := by linarith
  have hX1 : X ≤ 1 := by linarith
  have hc : 0 ≤ 2*(1+t)-(3*l-2)*(1+t)^2 := by nlinarith
  -- the second alternative for the label
  have alt : (3*l-2)*Y ≤ (3*l-2)*((1+t)^2*V-(1+t)*X) := by
    apply mul_le_mul_of_nonneg_left _ hJ
    have := mul_le_mul_of_nonneg_left hV3 (sq_nonneg (1+t))
    have e : (1+t)^2*(X/(1+t) + Y/(1+t)^2) = (1+t)*X+Y := by field_simp
    linarith
  have γ0 : 0 ≤ (2-f)*(2*t)*((1+t)*(1+(1+t))) := by positivity
  rcases le_total f X with h | h
  · -- between f and 1
    have g := between (α := (2-f)*(-(2*(1+t)-(3*l-2)*(1+t)^2) - 2*t*(1+(1+t))) + l*f + p*((1+t)*(1-f)))
      (β := (2-f)*(2*l-(3*l-2)*(1+t)+2*t) - p*(2-f))
      (δ := (2-f)*(2*(1+t)-(3*l-2)*(1+t)^2)*t) γ0
      (by positivity) hT ht hf0 h hX1 ?_ ?_
    · have b1 := bump (T := 1+t) (x := X) (by positivity)
      have b2 := dfrac (t := t) (x := X) (by positivity)
      have v := mul_le_mul_of_nonneg_left hV2 (mul_nonneg hb.le hc)
      have w := mul_le_mul_of_nonneg_left alt hb.le
      rw [b2] at v
      rw [b1]
      linear_combination g + v + w
    · have b1 := bump (T := 1+t) (x := f) (by positivity)
      have b2 := dfrac (t := t) (x := f) (by positivity)
      have m := K.mid
      rw [b1, b2] at m
      linear_combination m
    · have m := K.one
      have e1 : (1+t)*(1+(1+t))/((1+t)+1) = 1+t := by field_simp; ring
      have e2 : (2*(1+t)-(3*l-2)*(1+t)^2)*(t/(t+1)) = (2-(3*l-2)*(1+t))*t := by field_simp; ring
      linear_combination m + (2-f)*(2*t)*e1 + (2-f)*e2
  -- on the left of f the floor is f/(f+t)
  have second (P : ℝ) (hP : 0 ≤ P) (hPX : P ≤ X)
      (hk : (2-f)*((2*l-(3*l-2)*(1+t))*P - (2*(1+t)-(3*l-2)*(1+t)^2)*(f/(f+t))
        - 2*t*(P*(1-P)/(1+t+P))) + l*f ≤ p*((2-f)*P-(1+t)*(1-f))) :
      (2-f)*(2*l*X + (3*l-2)*Y - 2*t*(X*(1-X)/(1+t+X)) - 2*(1+t)*V) + l*f ≤
        p*((2-f)*X-(1+t)*(1-f)) := by
    have g := between (α := (2-f)*(-(2*(1+t)-(3*l-2)*(1+t)^2)*(f/(f+t)) - 2*t*(1+(1+t))) + l*f
        + p*((1+t)*(1-f)))
      (β := (2-f)*(2*l-(3*l-2)*(1+t)+2*t) - p*(2-f)) (δ := 0) γ0 le_rfl hT ht hP hPX h ?_ ?_
    · have b1 := bump (T := 1+t) (x := X) (by positivity)
      have v := mul_le_mul_of_nonneg_left hV1 (mul_nonneg hb.le hc)
      have w := mul_le_mul_of_nonneg_left alt hb.le
      rw [b1]
      rw [zero_div] at g
      linear_combination g + v + w
    · have b1 := bump (T := 1+t) (x := P) (by positivity)
      rw [b1] at hk
      rw [zero_div]
      linear_combination hk
    · have b1 := bump (T := 1+t) (x := f) (by positivity)
      have m := K.mid
      rw [b1] at m
      rw [zero_div]
      linear_combination m
  rcases le_total ((2+t)*f-1) 0 with fl | fl
  · refine second 0 le_rfl hX ?_
    have m := K.low fl
    simp only [mul_zero, zero_mul, zero_div, sub_zero, zero_sub]
    linear_combination m
  obtain ⟨x, hx⟩ : ∃ x, x = ((2+t)*f-1)/(f+t) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ div_nonneg fl hft.le
  have cr := K.cross fl x hx
  have swap : (1+t)^2*(f/(f+t)) = 1 + t*x := by rw [hx]; field_simp; ring
  rcases le_total x X with hxX | hxX
  · refine second x hx0 hxX ?_
    linear_combination cr + (2-f)*(3*l-2)*swap
  · have g := between (α := (2-f)*((3*l-2)-2*(1+t)*(f/(f+t)) - 2*t*(1+(1+t))) + l*f
        + p*((1+t)*(1-f)))
      (β := (2-f)*(2*l-(3*l-2)+2*t) - p*(2-f)) (δ := 0) γ0 le_rfl hT ht le_rfl hX hxX ?_ ?_
    · have b1 := bump (T := 1+t) (x := X) (by positivity)
      have v := mul_le_mul_of_nonneg_left hV1 (mul_nonneg hb.le (show 0 ≤ 2*(1+t) by positivity))
      have w := mul_le_mul_of_nonneg_left (show Y ≤ 1-X by linarith) (mul_nonneg hb.le hJ)
      rw [b1]
      rw [zero_div] at g
      linear_combination g + v + w
    · have m := K.high fl
      have e1 : (1+t)*(1+(1+t))/((1+t)+0) = 1+(1+t) := by field_simp; ring
      rw [zero_div]
      linear_combination m + (2-f)*(2*t)*e1
    · have b1 := bump (T := 1+t) (x := x) (by positivity)
      rw [b1] at cr
      rw [zero_div]
      linear_combination cr

end Integral

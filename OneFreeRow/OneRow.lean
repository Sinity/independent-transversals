module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimates for one or two rows

A row is a finite set `V` of labels with masses `m v ≥ 0` of sum at most `2`. When a leaf of a tree
of rows is removed, its contribution becomes a weight `g` on the labels of its neighbour. A weight
is *loaded* with parameter `a` if `g v ≥ 2 - a - ρ v`, where `ρ v` is the mass of the removed
neighbours of `v`, and the integral of `ρ` is at most `2 - a`, the mass of the removed row.
-/

@[expose] public section

namespace OneFreeRow

open Finset

variable {V : Type*} [Fintype V]

/-- The weight `g` dominates the contribution of one leaf of mass `2 - a`. -/
structure Loaded (m g ρ : V → ℝ) (a : ℝ) : Prop where
  ge : ∀ v, 2 - a - ρ v ≤ g v
  sum_le : ∑ v, m v * ρ v ≤ 2 - a

/-- The integral of `g` is at least the mass minus `a`, also if some of the mass is removed. -/
def Double (m g : V → ℝ) (a : ℝ) : Prop :=
  ∀ m' : V → ℝ, (∀ v, 0 ≤ m' v) → (∀ v, m' v ≤ m v) → 1 ≤ ∑ v, m' v →
    ∑ v, m' v - a ≤ ∑ v, m' v * g v

/-- A row with two leaves, the first with the smaller mass. -/
theorem sum_mul_ge_of_two_leaves {m G ρ r : V → ℝ} {a b : ℝ} (hm : ∀ v, 0 ≤ m v) (hb : 0 ≤ b)
    (hba : b ≤ a) (hab : a + b ≤ 1) (hρ : ∀ v, 0 ≤ ρ v) (hr : ∀ v, 0 ≤ r v)
    (hρr : ∀ v, ρ v + r v ≤ 1) (hG : ∀ v, (2 - a - ρ v) * (2 - b - r v) ≤ G v)
    (hint : ∑ v, m v * ρ v ≤ 2 - a) :
    (2 - a) * ((∑ v, m v) * (1 - b) - (a - b)) ≤ ∑ v, m v * G v := by
  have hpoint : ∀ v, (2 - a) * (1 - b) - (a - b) * ρ v ≤ G v := by
    intro v
    refine le_trans ?_ (hG v)
    have h1 : 0 ≤ 2 - a - ρ v := by linarith [hr v, hρr v]
    have h2 : 0 ≤ 1 - ρ v - r v := by linarith [hρr v]
    have h3 : 0 ≤ 1 - ρ v := by linarith [hr v]
    nlinarith [mul_nonneg h1 h2, mul_nonneg (hρ v) h3]
  calc (2 - a) * ((∑ v, m v) * (1 - b) - (a - b))
      ≤ (2 - a) * (1 - b) * ∑ v, m v - (a - b) * ∑ v, m v * ρ v := by
        nlinarith [mul_le_mul_of_nonneg_left hint (sub_nonneg.mpr hba)]
    _ = ∑ v, m v * ((2 - a) * (1 - b) - (a - b) * ρ v) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun v _ ↦ by ring
    _ ≤ _ := sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hpoint v) (hm v)

private theorem sum_mul_ge {m G ρ r : V → ℝ} {a b : ℝ} (hm : ∀ v, 0 ≤ m v) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b ≤ 1) (hρ : ∀ v, 0 ≤ ρ v) (hr : ∀ v, 0 ≤ r v)
    (hρr : ∀ v, ρ v + r v ≤ 1) (hG : ∀ v, (2 - a - ρ v) * (2 - b - r v) ≤ G v)
    (hint : ∑ v, m v * ρ v ≤ 2 - a) (hint' : ∑ v, m v * r v ≤ 2 - b)
    (h1 : 1 ≤ ∑ v, m v) (h2 : ∑ v, m v ≤ 2) :
    ∑ v, m v - (a + b) ≤ ∑ v, m v * G v ∧
      (∑ v, m v - 1) * (2 - (a + b)) ≤ ∑ v, m v * G v := by
  have key : ∀ x y c : ℝ, 0 ≤ y → y ≤ x → x + y ≤ 1 → 1 ≤ c → c ≤ 2 →
      c - (x + y) ≤ (2 - x) * (c * (1 - y) - (x - y)) ∧
        (c - 1) * (2 - (x + y)) ≤ (2 - x) * (c * (1 - y) - (x - y)) := by
    intro x y c hy hyx hxy hc1 hc2
    have e1 : 0 ≤ 1 - x := by linarith
    have e2 : 0 ≤ c - 1 := by linarith
    have e3 : 0 ≤ 2 - c := by linarith
    have e4 : 0 ≤ 1 - x - y := by linarith
    have e5 : 0 ≤ x := by linarith
    constructor
    · nlinarith [mul_nonneg e1 e2, mul_nonneg e1 e3, mul_nonneg e4 e2, mul_nonneg e4 e3,
        mul_nonneg (mul_nonneg e1 e4) e2, mul_nonneg (mul_nonneg e1 e1) e3, mul_nonneg hy e3,
        mul_nonneg (mul_nonneg e1 e4) e3, mul_nonneg (mul_nonneg hy e5) e3, mul_nonneg e5 e3,
        mul_nonneg (mul_nonneg e1 hy) e3]
    · nlinarith [mul_nonneg e1 e2, mul_nonneg e1 e3, mul_nonneg e4 e2, mul_nonneg e4 e3,
        mul_nonneg (mul_nonneg e1 e4) e2, mul_nonneg (mul_nonneg e1 e1) e3, mul_nonneg hy e3,
        mul_nonneg (mul_nonneg e1 e4) e3, mul_nonneg (mul_nonneg hy e5) e3, mul_nonneg e5 e3,
        mul_nonneg (mul_nonneg e1 hy) e3]
  rcases le_total b a with h | h
  · have h3 := sum_mul_ge_of_two_leaves hm hb h hab hρ hr hρr hG hint
    have h4 := key a b _ hb h hab h1 h2
    exact ⟨h4.1.trans h3, h4.2.trans h3⟩
  · have h3 := sum_mul_ge_of_two_leaves (G := G) hm ha h (by linarith) hr hρ
      (fun v ↦ by linarith [hρr v]) (fun v ↦ by rw [mul_comm]; exact hG v) hint'
    have h4 := key b a _ ha h (by linarith) h1 h2
    rw [add_comm b a] at h4
    exact ⟨h4.1.trans h3, h4.2.trans h3⟩

/-- **Two leaves combine to one.** The product of two loaded weights is loaded, and its integral
is at least the mass minus the sum of the parameters. -/
theorem Loaded.mul {m g₁ g₂ ρ r : V → ℝ} {a b : ℝ} (h₁ : Loaded m g₁ ρ a) (h₂ : Loaded m g₂ r b)
    (hm : ∀ v, 0 ≤ m v) (hm2 : ∑ v, m v ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hρ : ∀ v, 0 ≤ ρ v) (hr : ∀ v, 0 ≤ r v) (hρr : ∀ v, ρ v + r v ≤ 1) :
    ∃ ρ' : V → ℝ, (∀ v, 0 ≤ ρ' v) ∧ (∀ v, ρ' v ≤ ρ v + r v) ∧
      Loaded m (fun v ↦ g₁ v * g₂ v) ρ' (a + b) ∧ Double m (fun v ↦ g₁ v * g₂ v) (a + b) := by
  classical
  have h1 : ∀ v, 0 ≤ 2 - a - ρ v := fun v ↦ by linarith [hr v, hρr v]
  have h2 : ∀ v, 0 ≤ 2 - b - r v := fun v ↦ by linarith [hρ v, hρr v]
  have hG : ∀ v, (2 - a - ρ v) * (2 - b - r v) ≤ g₁ v * g₂ v := fun v ↦
    mul_le_mul (h₁.ge v) (h₂.ge v) (h2 v) ((h1 v).trans (h₁.ge v))
  have hG0 : ∀ v, 0 ≤ g₁ v * g₂ v := fun v ↦ (mul_nonneg (h1 v) (h2 v)).trans (hG v)
  have hsub : ∀ m' : V → ℝ, (∀ v, 0 ≤ m' v) → (∀ v, m' v ≤ m v) → 1 ≤ ∑ v, m' v →
      ∑ v, m' v - (a + b) ≤ ∑ v, m' v * (g₁ v * g₂ v) ∧
        (∑ v, m' v - 1) * (2 - (a + b)) ≤ ∑ v, m' v * (g₁ v * g₂ v) := by
    intro m' h0 hle hone
    exact sum_mul_ge h0 ha hb hab hρ hr hρr hG
      ((sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hle v) (hρ v)).trans h₁.sum_le)
      ((sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hle v) (hr v)).trans h₂.sum_le) hone
      ((sum_le_sum fun v _ ↦ hle v).trans hm2)
  refine ⟨fun v ↦ max 0 (2 - (a + b) - g₁ v * g₂ v), fun v ↦ le_max_left _ _, fun v ↦ ?_,
    ⟨fun v ↦ ?_, ?_⟩, fun m' h0 hle hone ↦ (hsub m' h0 hle hone).1⟩
  · refine max_le (add_nonneg (hρ v) (hr v)) ?_
    have h3 : 0 ≤ 1 - a - ρ v + (1 - b - r v) := by linarith [hρr v]
    nlinarith [hG v, mul_nonneg (add_nonneg ha (hρ v)) (add_nonneg hb (hr v))]
  · linarith [le_max_right 0 (2 - (a + b) - g₁ v * g₂ v)]
  -- Integrate over the labels at which the new `ρ` is positive.
  set m' : V → ℝ := fun v ↦ if 0 ≤ 2 - (a + b) - g₁ v * g₂ v then m v else 0 with hm'
  have h0 : ∀ v, 0 ≤ m' v := fun v ↦ by
    simp only [hm']; split_ifs; exacts [hm v, le_rfl]
  have hle : ∀ v, m' v ≤ m v := fun v ↦ by
    simp only [hm']; split_ifs; exacts [le_rfl, hm v]
  have heq : ∑ v, m v * max 0 (2 - (a + b) - g₁ v * g₂ v)
      = (∑ v, m' v) * (2 - (a + b)) - ∑ v, m' v * (g₁ v * g₂ v) := by
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [hm']
    split_ifs with h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left (not_le.mp h).le]; ring
  rw [heq]
  rcases le_total 1 (∑ v, m' v) with hone | hone
  · linarith [(hsub m' h0 hle hone).2]
  · have h3 : 0 ≤ ∑ v, m' v * (g₁ v * g₂ v) := sum_nonneg fun v _ ↦ mul_nonneg (h0 v) (hG0 v)
    nlinarith

section TwoRows

variable {W Y : Type*} [Fintype W] [Fintype Y]

/-- **A loaded leaf costs little.** Let the row `W` have mass `2 - b` and a weight loaded with
parameter `a`. Then the completions `h y` in `W` of the labels `y` of a set of mass `c` in the next
row have integral at least `c - (a + b)`. The number `k w y` is `1` if `w` and `y` are not adjacent
and `0` otherwise. -/
theorem Loaded.sum_completions_ge {m g ρ : W → ℝ} {a b : ℝ} (hg : Loaded m g ρ a) {p : Y → ℝ}
    {k : W → Y → ℝ} (hm : ∀ w, 0 ≤ m w) (hb : ∑ w, m w = 2 - b) (hb0 : 0 ≤ b) (ha : 0 ≤ a)
    (hab : a + b ≤ 1) (hρ : ∀ w, 0 ≤ ρ w) (hp : ∀ y, 0 ≤ p y) (hp2 : ∑ y, p y ≤ 2)
    (hk : ∀ w y, 0 ≤ k w y) (hk1 : ∀ w y, k w y ≤ 1) (hw : ∀ w, ρ w + ∑ y, p y * (1 - k w y) ≤ 1)
    (hy : ∀ y, ∑ w, m w * (1 - k w y) ≤ 1) :
    ∑ y, p y - (a + b) ≤ ∑ y, p y * ∑ w, m w * g w * k w y := by
  set c := ∑ y, p y with hc
  set r : W → ℝ := fun w ↦ ∑ y, p y * (1 - k w y) with hr
  have hr0 : ∀ w, 0 ≤ r w := fun w ↦
    sum_nonneg fun y _ ↦ mul_nonneg (hp y) (by linarith [hk1 w y])
  have hc0 : 0 ≤ c := sum_nonneg fun y _ ↦ hp y
  have hρ1 : ∀ w, ρ w ≤ 1 := fun w ↦ by linarith [hr0 w, hw w]
  have hg1 : ∀ w, 1 - a ≤ g w := fun w ↦ by linarith [hg.ge w, hρ1 w]
  rcases le_total c 1 with hc1 | hc1
  · -- Every label has completions of mass at least `(1 - a) (1 - b)`.
    have h : ∀ y, 1 - (a + b) ≤ ∑ w, m w * g w * k w y := by
      intro y
      have h1 : 1 - b ≤ ∑ w, m w * k w y := by
        have := hy y
        simp only [mul_sub, mul_one, sum_sub_distrib, hb] at this
        linarith
      calc 1 - (a + b) ≤ (1 - a) * ∑ w, m w * k w y := by
            nlinarith [mul_nonneg ha hb0]
        _ ≤ _ := by
            rw [mul_sum]
            refine sum_le_sum fun w _ ↦ ?_
            nlinarith [mul_le_mul_of_nonneg_left (hg1 w) (mul_nonneg (hm w) (hk w y))]
    calc c - (a + b) ≤ c * (1 - (a + b)) := by nlinarith
      _ = ∑ y, p y * (1 - (a + b)) := by rw [hc, sum_mul]
      _ ≤ _ := sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (h y) (hp y)
  -- Exchange the sums.
  have hswap : ∑ y, p y * ∑ w, m w * g w * k w y = ∑ w, m w * (g w * (c - r w)) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ ↦ ?_
    have : c - r w = ∑ y, p y * k w y := by
      rw [hc, hr, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ ↦ by ring
    rw [this, mul_sum, mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  have hint : ∑ w, m w * r w ≤ c := by
    calc ∑ w, m w * r w = ∑ y, p y * ∑ w, m w * (1 - k w y) := by
          simp only [hr, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun y _ ↦ sum_congr rfl fun w _ ↦ by ring
      _ ≤ ∑ y, p y * 1 := sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hy y) (hp y)
      _ = c := by simp [hc]
  -- The integrand is at least a linear function of the smaller of the two leaves.
  have hlin : ∀ (s : W → ℝ) (α β : ℝ), ∑ w, m w * s w ≤ α →
      (∀ w, α * β - (β + 1 - α) * s w ≤ g w * (c - r w)) → 0 ≤ β + 1 - α →
      (2 - b) * (α * β) - (β + 1 - α) * α ≤ ∑ w, m w * (g w * (c - r w)) := by
    intro s α β hs hpt h0
    calc (2 - b) * (α * β) - (β + 1 - α) * α
        ≤ (2 - b) * (α * β) - (β + 1 - α) * ∑ w, m w * s w := by
          nlinarith [mul_le_mul_of_nonneg_left hs h0]
      _ = ∑ w, m w * (α * β - (β + 1 - α) * s w) := by
          rw [← hb, sum_mul, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun w _ ↦ by ring
      _ ≤ _ := sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hpt w) (hm w)
  rw [hswap]
  rcases le_total (2 - a) c with hac | hac
  · refine le_trans ?_ (hlin ρ (2 - a) (c - 1) hg.sum_le (fun w ↦ ?_) (by linarith))
    · nlinarith [mul_nonneg (show 0 ≤ 1 - a by linarith) (show 0 ≤ c - (a + b) by linarith),
        mul_nonneg (show 0 ≤ 2 - a by linarith) (mul_nonneg hb0 (sub_nonneg.mpr hp2))]
    · have h1 : c - 1 + ρ w ≤ c - r w := by linarith [hw w]
      have h2 : 0 ≤ 2 - a - ρ w := by linarith [hρ1 w]
      have h3 := mul_le_mul (hg.ge w) h1 (by linarith [hρ w]) (h2.trans (hg.ge w))
      nlinarith [mul_nonneg (hρ w) (sub_nonneg.mpr (hρ1 w))]
  · refine le_trans ?_ (hlin r c (1 - a) hint (fun w ↦ ?_) (by linarith))
    · nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (show 0 ≤ c - (a + b) by linarith),
        mul_nonneg hc0 (mul_nonneg ha hb0)]
    · have hr1 : r w ≤ 1 := by linarith [hρ w, hw w]
      have h1 : 1 - a + r w ≤ g w := by linarith [hg.ge w, hw w]
      have h2 : 0 ≤ c - r w := by linarith
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      nlinarith [mul_nonneg (hr0 w) (sub_nonneg.mpr hr1)]

end TwoRows

end OneFreeRow

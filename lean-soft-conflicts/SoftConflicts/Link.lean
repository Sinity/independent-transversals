module

public import SoftConflicts.Second

@[expose] public section

/-!
# One pair of rows

For the conflicts `c` between two rows let `X` and `Y` be the labels with load more than `1 / 4`.
Then `c` is close to the indicator of `X × Y`, and `X` and `Y` are close to halves of their rows, or
one of them is small. All errors are at most a multiple of the defect.
-/

namespace SoftConflicts

open Finset
open scoped BigOperators Classical

variable {V : Type*} [Fintype V]

/-- The indicator of a set of labels. -/
noncomputable def ind (X : Finset V) (a : V) : ℝ := if a ∈ X then 1 else 0

omit [Fintype V] in
theorem ind_nonneg (X : Finset V) (a : V) : 0 ≤ ind X a := by unfold ind; split_ifs <;> norm_num

omit [Fintype V] in
theorem ind_le_one (X : Finset V) (a : V) : ind X a ≤ 1 := by unfold ind; split_ifs <;> norm_num

/-- The share of a set of labels. -/
noncomputable def share (X : Finset V) : ℝ := 𝔼 a, ind X a

theorem share_eq (X : Finset V) : share X = #X / Fintype.card V := by
  simp [share, ind, Fintype.expect_eq_sum_div_card]

theorem share_nonneg (X : Finset V) : 0 ≤ share X := expect_nonneg fun a _ => ind_nonneg X a

variable [Nonempty V]

theorem share_le_one (X : Finset V) : share X ≤ 1 :=
  expect_le univ_nonempty fun a _ => ind_le_one X a

/-- The labels with load more than `1 / 4`. -/
noncomputable def heavy (r : V → ℝ) : Finset V := {a | 1 / 4 < r a}

/-- The estimates for one pair of rows. `D` is the defect, and `T` bounds the three errors. -/
theorem link_bounds {c : V → V → ℝ} {r t : V → ℝ} (h0 : ∀ a b, 0 ≤ c a b) (h1 : ∀ a b, c a b ≤ 1)
    (hr : ∀ a, 𝔼 b, c a b = r a) (ht : ∀ b, 𝔼 a, c a b = t b)
    (hr2 : ∀ a, r a ≤ 1 / 2) (ht2 : ∀ b, t b ≤ 1 / 2) :
    ∃ T : ℝ, T ≤ 12 * (𝔼 a, 𝔼 b, (c a b * (2 * (1 / 2 - r a) * (1 / 2 - t b) + 1 / 4 - r a * t b) +
        (1 - c a b) * (r a * t b))) ∧
      𝔼 a, 𝔼 b, |c a b - ind (heavy r) a * ind (heavy t) b| ≤ T ∧
      share (heavy r) * |share (heavy t) - 1 / 2| ≤ T ∧
      share (heavy t) * |share (heavy r) - 1 / 2| ≤ T := by
  have hr0 : ∀ a, 0 ≤ r a := fun a => hr a ▸ expect_nonneg fun b _ => h0 a b
  have ht0 : ∀ b, 0 ≤ t b := fun b => ht b ▸ expect_nonneg fun a _ => h0 a b
  set X := heavy r
  set Y := heavy t
  let p : V → ℝ := fun a => min (r a) (1 / 2 - r a)
  let q : V → ℝ := fun b => min (t b) (1 / 2 - t b)
  let M : ℝ := 𝔼 a, 𝔼 b, (1 - c a b) * (ind X a * ind Y b)
  -- on both sides of `1 / 4` the minimum is known
  have pX : ∀ {r : V → ℝ} (a : V), (ind (heavy r) a = 1 ∧ 1 / 4 < r a ∧
      min (r a) (1 / 2 - r a) = 1 / 2 - r a) ∨
      (ind (heavy r) a = 0 ∧ r a ≤ 1 / 4 ∧ min (r a) (1 / 2 - r a) = r a) := by
    intro r a
    by_cases h : 1 / 4 < r a
    · exact .inl ⟨by simp only [ind, heavy, mem_filter, mem_univ, true_and, h, ite_true], h,
        min_eq_right (by linarith)⟩
    · exact .inr ⟨by simp only [ind, heavy, mem_filter, mem_univ, true_and, h, ite_false],
        not_lt.mp h, min_eq_left (by linarith)⟩
  have cr : ∀ g : V → ℝ, 𝔼 a, 𝔼 b, c a b * g a = 𝔼 a, r a * g a := fun g =>
    expect_congr rfl fun a _ => by rw [← expect_mul, hr]
  have ct : ∀ g : V → ℝ, 𝔼 a, 𝔼 b, c a b * g b = 𝔼 b, t b * g b := fun g => by
    rw [expect_comm]
    exact expect_congr rfl fun b _ => by rw [← expect_mul, ht]
  have outX : 𝔼 a, r a * (1 - ind X a) ≤ 𝔼 a, p a := expect_le_expect fun a _ => by
    rcases pX (r := r) a with ⟨h, -, h'⟩ | ⟨h, -, h'⟩ <;> simp only [X, p, h, h'] <;>
      linarith [hr2 a]
  have outY : 𝔼 b, t b * (1 - ind Y b) ≤ 𝔼 b, q b := expect_le_expect fun b _ => by
    rcases pX (r := t) b with ⟨h, -, h'⟩ | ⟨h, -, h'⟩ <;> simp only [Y, q, h, h'] <;>
      linarith [ht2 b]
  have inX : 𝔼 a, ind X a * (1 / 2 - r a) ≤ 𝔼 a, p a := expect_le_expect fun a _ => by
    rcases pX (r := r) a with ⟨h, -, h'⟩ | ⟨h, -, h'⟩ <;> simp only [X, p, h, h'] <;>
      linarith [hr0 a]
  have inY : 𝔼 b, ind Y b * (1 / 2 - t b) ≤ 𝔼 b, q b := expect_le_expect fun b _ => by
    rcases pX (r := t) b with ⟨h, -, h'⟩ | ⟨h, -, h'⟩ <;> simp only [Y, q, h, h'] <;>
      linarith [ht0 b]
  have cX : 𝔼 a, 𝔼 b, c a b * (1 - ind X a) ≤ 𝔼 a, p a := (cr _).trans_le outX
  have cY : 𝔼 a, 𝔼 b, c a b * (1 - ind Y b) ≤ 𝔼 b, q b := (ct _).trans_le outY
  refine ⟨(𝔼 a, p a) + (𝔼 b, q b) + M, ?_, ?_, ?_, ?_⟩
  · -- the defect bounds all errors
    have four : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 → min r (1 / 2 - r) ≤ 4 * (r * (1 / 2 - r)) := by
      intro r h0 h1
      rcases min_cases r (1 / 2 - r) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith
    have hP : 𝔼 a, p a ≤ 4 * 𝔼 a, 𝔼 b, c a b * (1 / 2 - r a) := by
      rw [cr, mul_expect]
      exact expect_le_expect fun a _ => four _ (hr0 a) (hr2 a)
    have hQ : 𝔼 b, q b ≤ 4 * 𝔼 a, 𝔼 b, c a b * (1 / 2 - t b) := by
      rw [ct, mul_expect]
      exact expect_le_expect fun b _ => four _ (ht0 b) (ht2 b)
    have hM : M ≤ 𝔼 a, 𝔼 b, (12 * ((1 - c a b) * (r a * t b)) + (p a + q b) / 2) := by
      refine expect_le_expect fun a _ => expect_le_expect fun b _ => ?_
      have hc := sub_nonneg.mpr (h1 a b)
      have hp : 0 ≤ p a := le_min (hr0 a) (by linarith [hr2 a])
      have hq : 0 ≤ q b := le_min (ht0 b) (by linarith [ht2 b])
      have hrt := mul_nonneg hc (mul_nonneg (hr0 a) (ht0 b))
      rcases pX (r := r) a with ⟨h, h3, h'⟩ | ⟨h, -, -⟩
      · rcases pX (r := t) b with ⟨k, k3, k'⟩ | ⟨k, -, -⟩
        · simp only [X, Y, p, q, h, h', k, k']
          have hc1 := h0 a b
          have a0 := hr2 a
          have b0 := ht2 b
          have h5 : 1 ≤ 12 * (r a * t b) + ((1 / 2 - r a) + (1 / 2 - t b)) / 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h5 hc]
        · simp only [Y, k, mul_zero]; positivity
      · simp only [X, h, zero_mul, mul_zero]; positivity
    have e1 : 𝔼 a, 𝔼 b, (12 * ((1 - c a b) * (r a * t b)) + (p a + q b) / 2) =
        12 * (𝔼 a, 𝔼 b, (1 - c a b) * (r a * t b)) + ((𝔼 a, p a) + 𝔼 b, q b) / 2 := by
      simp only [expect_add_distrib, ← mul_expect, ← expect_div, expect_const univ_nonempty]
    have e2 : (𝔼 a, 𝔼 b, c a b * (1 / 2 - r a)) / 2 + (𝔼 a, 𝔼 b, c a b * (1 / 2 - t b)) / 2 +
        𝔼 a, 𝔼 b, (1 - c a b) * (r a * t b) ≤
        𝔼 a, 𝔼 b, (c a b * (2 * (1 / 2 - r a) * (1 / 2 - t b) + 1 / 4 - r a * t b) +
          (1 - c a b) * (r a * t b)) := by
      simp only [expect_div, ← expect_add_distrib]
      refine expect_le_expect fun a _ => expect_le_expect fun b _ => ?_
      have := mul_nonneg (h0 a b) (mul_nonneg (sub_nonneg.mpr (hr2 a)) (sub_nonneg.mpr (ht2 b)))
      nlinarith
    linarith
  · calc _ ≤ 𝔼 a, 𝔼 b, (c a b * (1 - ind X a) + c a b * (1 - ind Y b) +
          (1 - c a b) * (ind X a * ind Y b)) := by
          refine expect_le_expect fun a _ => expect_le_expect fun b _ => ?_
          have hc := h0 a b
          have hc1 := h1 a b
          rcases pX (r := r) a with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;>
            rcases pX (r := t) b with ⟨k, -, -⟩ | ⟨k, -, -⟩ <;> simp only [X, Y, h, k] <;>
            rw [abs_le] <;> constructor <;> linarith
      _ ≤ _ := by
          simp only [expect_add_distrib]
          exact add_le_add (add_le_add cX cY) le_rfl
  · -- for a heavy label of the first row
    have h : ∀ a, |share Y - 1 / 2| ≤ (1 / 2 - r a) + 𝔼 b, c a b * (1 - ind Y b) +
        𝔼 b, (1 - c a b) * ind Y b := by
      intro a
      have e : share Y = r a - (𝔼 b, c a b * (1 - ind Y b)) + 𝔼 b, (1 - c a b) * ind Y b := by
        rw [share, ← hr, ← expect_sub_distrib, ← expect_add_distrib]
        exact expect_congr rfl fun b _ => by ring
      have b1 : 0 ≤ 𝔼 b, c a b * (1 - ind Y b) :=
        expect_nonneg fun b _ => mul_nonneg (h0 a b) (sub_nonneg.mpr (ind_le_one Y b))
      have b2 : 0 ≤ 𝔼 b, (1 - c a b) * ind Y b :=
        expect_nonneg fun b _ => mul_nonneg (sub_nonneg.mpr (h1 a b)) (ind_nonneg Y b)
      rw [abs_le]
      constructor <;> linarith [hr2 a]
    calc share X * |share Y - 1 / 2| = 𝔼 a, ind X a * |share Y - 1 / 2| := by
          rw [share, expect_mul]
      _ ≤ 𝔼 a, (ind X a * (1 / 2 - r a) + (𝔼 b, c a b * (1 - ind Y b)) +
          𝔼 b, (1 - c a b) * (ind X a * ind Y b)) := by
          refine expect_le_expect fun a _ => ?_
          have b1 : 0 ≤ 𝔼 b, c a b * (1 - ind Y b) :=
            expect_nonneg fun b _ => mul_nonneg (h0 a b) (sub_nonneg.mpr (ind_le_one Y b))
          have e : 𝔼 b, (1 - c a b) * (ind X a * ind Y b) =
              ind X a * 𝔼 b, (1 - c a b) * ind Y b := by
            rw [mul_expect]
            exact expect_congr rfl fun b _ => by ring
          rw [e]
          have := mul_le_mul_of_nonneg_left (h a) (ind_nonneg X a)
          nlinarith [mul_le_mul_of_nonneg_right (ind_le_one X a) b1]
      _ ≤ _ := by
          simp only [expect_add_distrib]
          exact add_le_add (add_le_add inX cY) le_rfl
  · have h : ∀ b, |share X - 1 / 2| ≤ (1 / 2 - t b) + 𝔼 a, c a b * (1 - ind X a) +
        𝔼 a, (1 - c a b) * ind X a := by
      intro b
      have e : share X = t b - (𝔼 a, c a b * (1 - ind X a)) + 𝔼 a, (1 - c a b) * ind X a := by
        rw [share, ← ht, ← expect_sub_distrib, ← expect_add_distrib]
        exact expect_congr rfl fun a _ => by ring
      have b1 : 0 ≤ 𝔼 a, c a b * (1 - ind X a) :=
        expect_nonneg fun a _ => mul_nonneg (h0 a b) (sub_nonneg.mpr (ind_le_one X a))
      have b2 : 0 ≤ 𝔼 a, (1 - c a b) * ind X a :=
        expect_nonneg fun a _ => mul_nonneg (sub_nonneg.mpr (h1 a b)) (ind_nonneg X a)
      rw [abs_le]
      constructor <;> linarith [ht2 b]
    rw [expect_comm] at cX
    have eM : M = 𝔼 b, 𝔼 a, (1 - c a b) * (ind X a * ind Y b) := expect_comm _ _ _
    calc share Y * |share X - 1 / 2| = 𝔼 b, ind Y b * |share X - 1 / 2| := by
          rw [share, expect_mul]
      _ ≤ 𝔼 b, (ind Y b * (1 / 2 - t b) + (𝔼 a, c a b * (1 - ind X a)) +
          𝔼 a, (1 - c a b) * (ind X a * ind Y b)) := by
          refine expect_le_expect fun b _ => ?_
          have b1 : 0 ≤ 𝔼 a, c a b * (1 - ind X a) :=
            expect_nonneg fun a _ => mul_nonneg (h0 a b) (sub_nonneg.mpr (ind_le_one X a))
          have e : 𝔼 a, (1 - c a b) * (ind X a * ind Y b) =
              ind Y b * 𝔼 a, (1 - c a b) * ind X a := by
            rw [mul_expect]
            exact expect_congr rfl fun a _ => by ring
          rw [e]
          have := mul_le_mul_of_nonneg_left (h b) (ind_nonneg Y b)
          nlinarith [mul_le_mul_of_nonneg_right (ind_le_one Y b) b1]
      _ ≤ _ := by
          simp only [expect_add_distrib, eM]
          linarith

end SoftConflicts

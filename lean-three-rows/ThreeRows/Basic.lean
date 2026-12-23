module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three independent choices without conflict

Three rows of labels carry probabilities, and some labels of different rows are in conflict. If for
every conflict the labels in conflict with one of its two ends have total mass at most `1`, then
independent random choices from the rows have no conflict with probability at least `2 / 9`.

The rows are `A`, `B`, `C` with weights `α`, `β`, `γ`, and the conflicts are functions `p`, `s`, `q`
with values `0` and `1` on `A × B`, `A × C`, `B × C`. The proof bounds, for every label, the
difference of its two degrees by quantities that add up to the probability (`row_bound`).
-/

@[expose] public section

namespace ThreeRows

open Finset

/-! ### Two inequalities for real numbers -/

theorem bracket {D h s : ℝ} (hD : D ≤ 1 / 3) (hh : 0 ≤ h) (hs : 0 ≤ s) :
    19 * D ^ 2 ≤ 21 * (D - h - s) ^ 2 + 10 * s + 16 * h := by
  nlinarith [sq_nonneg (h + s - 2 / 7 * D), sq_nonneg D,
    mul_nonneg (add_nonneg hh hs) (sub_nonneg.mpr hD)]

theorem sq_sub_le {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c ≤ 1) :
    (b - c) ^ 2 ≤ 19 * ((1 - b - c) * (b + c - 2 / 3) ^ 2 + b * (b - 1 / 3) ^ 2
      + c * (c - 1 / 3) ^ 2) := by
  have ha : 0 ≤ 1 - b - c := by linarith
  rcases le_total (1 / 2) (b + c) with h2 | h2
  · have key : (1 - b - c) * (b + c - 2 / 3) ^ 2 + b * (b - 1 / 3) ^ 2 + c * (c - 1 / 3) ^ 2
        = (b - c) ^ 2 * (b + c) ^ 2 / 4 + (1 - b - c) * b * (1 - b - c - b) ^ 2
          + (1 - b - c) * c * (1 - b - c - c) ^ 2
          + 3 / 2 * (b + c - 2 / 3) ^ 2 * (3 / 2 * (b + c - 2 / 3) ^ 2 + (b - c) ^ 2) := by ring
    have h3 : (1 / 2 : ℝ) ^ 2 ≤ (b + c) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (b - c))
    have h5 : 0 ≤ (1 - b - c) * b * (1 - b - c - b) ^ 2 := by positivity
    have h6 : 0 ≤ (1 - b - c) * c * (1 - b - c - c) ^ 2 := by positivity
    have h7 : 0 ≤ 3 / 2 * (b + c - 2 / 3) ^ 2 * (3 / 2 * (b + c - 2 / 3) ^ 2 + (b - c) ^ 2) := by
      positivity
    rw [key]
    linarith [sq_nonneg (b - c)]
  · have h3 : (1 / 6 : ℝ) ^ 2 ≤ (2 / 3 - (b + c)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h4 : (1 / 2 : ℝ) * (1 / 6) ^ 2 ≤ (1 - b - c) * (2 / 3 - (b + c)) ^ 2 :=
      mul_le_mul (by linarith) h3 (by positivity) ha
    have h5 : (b + c) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have h6 : 0 ≤ b * (b - 1 / 3) ^ 2 := by positivity
    have h7 : 0 ≤ c * (c - 1 / 3) ^ 2 := by positivity
    have h8 : (b + c - 2 / 3) ^ 2 = (2 / 3 - (b + c)) ^ 2 := by ring
    rw [h8]
    nlinarith [mul_nonneg hb hc]

/-- What the bound at a label with degrees `f` and `g` leaves over. -/
noncomputable def loss (f g : ℝ) : ℝ :=
  19 * ((1 - f - g) * (f + g - 2 / 3) ^ 2 + f * (f - 1 / 3) ^ 2 + g * (g - 1 / 3) ^ 2) - (f - g) ^ 2

theorem loss_nonneg {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (h : f + g ≤ 1) : 0 ≤ loss f g :=
  sub_nonneg.mpr (sq_sub_le hf hg h)

/-! ### Degrees and sums -/

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- The mass of the labels in conflict with `a`. -/
def deg (w : B → ℝ) (r : A → B → ℝ) (a : A) : ℝ := ∑ b, w b * r a b

/-- The mass of the labels in conflict with both `a` and `b`. -/
def codeg (w : C → ℝ) (r : A → C → ℝ) (t : B → C → ℝ) (a : A) (b : B) : ℝ :=
  ∑ c, w c * (r a c * t b c)

/-- The probability of three conflicts. -/
def tri (α : A → ℝ) (β : B → ℝ) (γ : C → ℝ) (p : A → B → ℝ) (s : A → C → ℝ) (q : B → C → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, α a * β b * γ c * (p a b * s a c * q b c)

omit [Fintype A] in
theorem deg_nonneg {w : B → ℝ} {r : A → B → ℝ} (hw : ∀ b, 0 ≤ w b)
    (hr : ∀ a b, r a b = 0 ∨ r a b = 1) (a : A) : 0 ≤ deg w r a :=
  sum_nonneg fun b _ ↦ mul_nonneg (hw b) (by rcases hr a b with h | h <;> simp [h])

omit [Fintype A] [Fintype B] in
theorem codeg_comm (w : C → ℝ) (r : A → C → ℝ) (t : B → C → ℝ) (a : A) (b : B) :
    codeg w t r b a = codeg w r t a b :=
  sum_congr rfl fun c _ ↦ by ring

omit [Fintype A] [Fintype B] in
theorem codeg_le {w : C → ℝ} {r : A → C → ℝ} {t : B → C → ℝ} (hw : ∀ c, 0 ≤ w c)
    (hr : ∀ a c, r a c = 0 ∨ r a c = 1) (ht : ∀ b c, t b c = 0 ∨ t b c = 1) (a : A) (b : B) :
    codeg w r t a b ≤ deg w r a :=
  sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
    (by rcases hr a c with h | h <;> rcases ht b c with h' | h' <;> simp [h, h']) (hw c)

theorem sum_mul_deg (α : A → ℝ) (β : B → ℝ) (p : A → B → ℝ) (F : B → ℝ) :
    ∑ a, α a * ∑ b, β b * (p a b * F b) = ∑ b, β b * (deg α (flip p) b * F b) := by
  simp only [deg, flip, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ by ring

theorem sum_deg (α : A → ℝ) (β : B → ℝ) (p : A → B → ℝ) :
    ∑ b, β b * deg α (flip p) b = ∑ a, α a * deg β p a := by
  have := sum_mul_deg α β p fun _ ↦ 1
  simp only [mul_one] at this
  exact this.symm

/-! ### The bound at one label -/

/-- What a label with degree sum `D` gives to each label in conflict with it. -/
noncomputable def give (D : ℝ) : ℝ := 21 * (D - 2 / 3) ^ 2 - 10 * D

/-- What a label with degrees `f` and `g` keeps. -/
noncomputable def keep (f g : ℝ) : ℝ :=
  21 * ((1 - f - g) * (f + g - 2 / 3) ^ 2) + 10 * (1 - f - g) * (f + g) + 32 * (f * g) - (f - g) ^ 2

theorem sum_bracket (w r d x : B → ℝ) (M g : ℝ) :
    ∑ b, w b * (r b * (21 * (d b - 2 / 3) ^ 2 + 10 * (M - d b + x b) + 16 * (g - x b)))
      = ∑ b, w b * (r b * give (d b)) + (∑ b, w b * r b) * (10 * M + 16 * g)
        - 6 * ∑ b, w b * (r b * x b) := by
  rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun b _ ↦ by unfold give; ring

theorem sum_bracket_ge {w r d x : B → ℝ} {f g : ℝ} (hw : ∀ b, 0 ≤ w b)
    (hr : ∀ b, r b = 0 ∨ r b = 1) (hf : ∑ b, w b * r b = f) (f0 : 0 ≤ f)
    (h : ∀ b, r b = 1 → x b ≤ g ∧ x b ≤ d b ∧ f + g + d b - x b ≤ 1) :
    19 * (f * (f - 1 / 3) ^ 2) ≤
      ∑ b, w b * (r b * (21 * (d b - 2 / 3) ^ 2 + 10 * (1 - f - g - d b + x b)
        + 16 * (g - x b))) := by
  calc 19 * (f * (f - 1 / 3) ^ 2) = ∑ b, w b * (r b * (19 * (1 / 3 - f) ^ 2)) := by
        have : ∑ b, w b * (r b * (19 * (1 / 3 - f) ^ 2)) = (∑ b, w b * r b) * (19 * (1 / 3 - f) ^ 2)
          := by rw [sum_mul]; exact sum_congr rfl fun b _ ↦ by ring
        rw [this, hf]; ring
    _ ≤ _ := by
        refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (hw b)
        rcases hr b with h0 | h1
        · simp [h0]
        · obtain ⟨h2, -, h3⟩ := h b h1
          have := bracket (D := 1 / 3 - f) (h := g - x b) (s := 1 - f - g - d b + x b)
            (by linarith) (by linarith) (by linarith)
          rw [h1, one_mul, one_mul]
          calc _ ≤ _ := this
            _ = _ := by ring

theorem label_bound {β : B → ℝ} {γ : C → ℝ} {p d x : B → ℝ} {s d' x' : C → ℝ} {f g : ℝ}
    (hβ : ∀ b, 0 ≤ β b) (hγ : ∀ c, 0 ≤ γ c) (hp : ∀ b, p b = 0 ∨ p b = 1)
    (hs : ∀ c, s c = 0 ∨ s c = 1) (hf : ∑ b, β b * p b = f) (hg : ∑ c, γ c * s c = g)
    (h1 : ∀ b, p b = 1 → x b ≤ g ∧ x b ≤ d b ∧ f + g + d b - x b ≤ 1)
    (h2 : ∀ c, s c = 1 → x' c ≤ f ∧ x' c ≤ d' c ∧ g + f + d' c - x' c ≤ 1) :
    f + g ≤ 1 ∧ loss f g ≤ keep f g + ∑ b, β b * (p b * give (d b))
      + ∑ c, γ c * (s c * give (d' c))
      - 6 * ∑ b, β b * (p b * x b) - 6 * ∑ c, γ c * (s c * x' c) := by
  have f0 : 0 ≤ f := by
    rw [← hf]
    exact sum_nonneg fun b _ ↦ mul_nonneg (hβ b) (by rcases hp b with h | h <;> simp [h])
  have g0 : 0 ≤ g := by
    rw [← hg]
    exact sum_nonneg fun c _ ↦ mul_nonneg (hγ c) (by rcases hs c with h | h <;> simp [h])
  have hfg : f + g ≤ 1 := by
    by_cases hb : ∃ b, p b = 1
    · obtain ⟨b, hb⟩ := hb
      obtain ⟨-, h3, h4⟩ := h1 b hb
      linarith
    by_cases hc : ∃ c, s c = 1
    · obtain ⟨c, hc⟩ := hc
      obtain ⟨-, h3, h4⟩ := h2 c hc
      linarith
    have hf' : f = 0 := by
      rw [← hf]
      exact sum_eq_zero fun b _ ↦ by rw [(hp b).resolve_right fun h ↦ hb ⟨b, h⟩, mul_zero]
    have hg' : g = 0 := by
      rw [← hg]
      exact sum_eq_zero fun c _ ↦ by rw [(hs c).resolve_right fun h ↦ hc ⟨c, h⟩, mul_zero]
    linarith
  have e1 := sum_bracket_ge hβ hp hf f0 h1
  have e2 := sum_bracket_ge hγ hs hg g0 h2
  rw [sum_bracket, hf] at e1
  rw [sum_bracket, hg] at e2
  have e4 : 0 ≤ (1 - f - g) * (f + g - 2 / 3) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  refine ⟨hfg, ?_⟩
  unfold keep loss
  linarith

/-! ### The bound for one row -/

theorem sum_five (α F U V X Y : A → ℝ) :
    ∑ a, α a * (F a + U a + V a - 6 * X a - 6 * Y a)
      = ∑ a, α a * F a + ∑ a, α a * U a + ∑ a, α a * V a - 6 * ∑ a, α a * X a
        - 6 * ∑ a, α a * Y a := by
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ ↦ by ring

variable {α : A → ℝ} {β : B → ℝ} {γ : C → ℝ} {p : A → B → ℝ} {s : A → C → ℝ} {q : B → C → ℝ}

theorem tri_eq_left : ∑ a, α a * ∑ b, β b * (p a b * codeg γ s q a b) = tri α β γ p s q := by
  simp only [tri, codeg, mul_sum]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ by ring

theorem tri_eq_right :
    ∑ a, α a * ∑ c, γ c * (s a c * codeg β p (flip q) a c) = tri α β γ p s q := by
  simp only [tri, codeg, flip, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ by ring

theorem tri_swap : tri β α γ (flip p) q s = tri α β γ p s q := by
  simp only [tri, flip]
  rw [sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ by ring

theorem tri_rotate : tri γ α β (flip s) (flip q) p = tri α β γ p s q := by
  simp only [tri, flip]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ by ring

/-- The bounds at the labels of the row `A`, added up. -/
theorem row_bound (hα : ∀ a, 0 ≤ α a) (hβ : ∀ b, 0 ≤ β b) (hγ : ∀ c, 0 ≤ γ c)
    (hp : ∀ a b, p a b = 0 ∨ p a b = 1) (hs : ∀ a c, s a c = 0 ∨ s a c = 1)
    (hq : ∀ b c, q b c = 0 ∨ q b c = 1)
    (h1 : ∀ a b, p a b = 1 → deg β p a + deg γ s a + (deg α (flip p) b + deg γ q b)
      - codeg γ s q a b ≤ 1)
    (h2 : ∀ a c, s a c = 1 → deg β p a + deg γ s a + (deg α (flip s) c + deg β (flip q) c)
      - codeg β p (flip q) a c ≤ 1) :
    (∀ a, deg β p a + deg γ s a ≤ 1) ∧ ∑ a, α a * loss (deg β p a) (deg γ s a) ≤
      ∑ a, α a * keep (deg β p a) (deg γ s a)
      + ∑ b, β b * (deg α (flip p) b * give (deg α (flip p) b + deg γ q b))
      + ∑ c, γ c * (deg α (flip s) c * give (deg α (flip s) c + deg β (flip q) c))
      - 12 * tri α β γ p s q := by
  have key : ∀ a, deg β p a + deg γ s a ≤ 1 ∧ loss (deg β p a) (deg γ s a) ≤
      keep (deg β p a) (deg γ s a)
      + ∑ b, β b * (p a b * give (deg α (flip p) b + deg γ q b))
      + ∑ c, γ c * (s a c * give (deg α (flip s) c + deg β (flip q) c))
      - 6 * ∑ b, β b * (p a b * codeg γ s q a b)
      - 6 * ∑ c, γ c * (s a c * codeg β p (flip q) a c) := by
    intro a
    refine label_bound hβ hγ (hp a) (hs a) rfl rfl
      (fun b hb ↦ ⟨codeg_le hγ hs hq a b, ?_, h1 a b hb⟩)
      fun c hc ↦ ⟨codeg_le hβ hp (fun c b ↦ hq b c) a c, ?_, ?_⟩
    · have e1 := codeg_le hγ hq hs b a
      rw [codeg_comm] at e1
      have e2 := deg_nonneg (r := flip p) hα (fun b a ↦ hp a b) b
      linarith
    · have e1 := codeg_le (r := flip q) hβ (fun c b ↦ hq b c) hp c a
      rw [codeg_comm] at e1
      have e2 := deg_nonneg (r := flip s) hα (fun c a ↦ hs a c) c
      linarith
    · linarith [h2 a c hc]
  refine ⟨fun a ↦ (key a).1, ?_⟩
  have := sum_le_sum fun a (_ : a ∈ univ) ↦ mul_le_mul_of_nonneg_left (key a).2 (hα a)
  rw [sum_five, sum_mul_deg, sum_mul_deg, tri_eq_left, tri_eq_right] at this
  linarith

/-- All that the labels of one row keep and give. -/
theorem sum_keep_add_give (h : ∑ a, α a = 1) (f g : A → ℝ) :
    ∑ a, α a * keep (f a) (g a) + ∑ a, α a * (f a * give (f a + g a))
      + ∑ a, α a * (g a * give (g a + f a))
      = 28 / 3 - 18 * ∑ a, α a * f a - 18 * ∑ a, α a * g a + 36 * ∑ a, α a * (f a * g a) := by
  have e : (28 / 3 : ℝ) = ∑ a, α a * (28 / 3) := by rw [← sum_mul, h, one_mul]
  rw [e]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ ↦ by unfold keep give; ring

/-! ### The probability of no conflict -/

/-- Inclusion and exclusion for the three possible conflicts. -/
theorem sum_no_conflict (hα : ∑ a, α a = 1) (hβ : ∑ b, β b = 1) (hγ : ∑ c, γ c = 1) :
    ∑ a, ∑ b, ∑ c, α a * β b * γ c * ((1 - p a b) * (1 - s a c) * (1 - q b c))
      = 1 - ∑ a, α a * deg β p a - ∑ a, α a * deg γ s a - ∑ b, β b * deg γ q b
        + ∑ a, α a * (deg β p a * deg γ s a) + ∑ b, β b * (deg α (flip p) b * deg γ q b)
        + ∑ c, γ c * (deg α (flip s) c * deg β (flip q) c) - tri α β γ p s q := by
  have e1 : ∀ a b, ∑ c, γ c * ((1 - s a c) * (1 - q b c))
      = 1 - deg γ s a - deg γ q b + codeg γ s q a b := by
    intro a b
    have : ∑ c, γ c * ((1 - s a c) * (1 - q b c))
        = ∑ c, γ c - deg γ s a - deg γ q b + codeg γ s q a b := by
      simp only [deg, codeg, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun c _ ↦ by ring
    rw [this, hγ]
  have e2 : ∀ a, ∑ b, β b * ((1 - p a b) * (1 - deg γ s a - deg γ q b + codeg γ s q a b))
      = (1 - deg γ s a) * (1 - deg β p a) - ∑ b, β b * deg γ q b
        + ∑ b, β b * (p a b * deg γ q b) + ∑ b, β b * codeg γ s q a b
        - ∑ b, β b * (p a b * codeg γ s q a b) := by
    intro a
    have : (1 - deg γ s a) * (1 - deg β p a) = ∑ b, β b * ((1 - deg γ s a) * (1 - p a b)) := by
      have e : ∑ b, β b * ((1 - deg γ s a) * (1 - p a b))
          = (1 - deg γ s a) * (∑ b, β b - ∑ b, β b * p a b) := by
        rw [← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun b _ ↦ by ring
      rw [e, hβ, deg, deg]
    rw [this]
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun b _ ↦ by ring
  have e3 : ∑ a, α a * ∑ b, β b * codeg γ s q a b
      = ∑ c, γ c * (deg α (flip s) c * deg β (flip q) c) := by
    rw [← sum_mul_deg]
    refine sum_congr rfl fun a _ ↦ ?_
    have := sum_mul_deg β γ q fun c ↦ s a c
    congr 1
    calc _ = ∑ b, β b * ∑ c, γ c * (q b c * s a c) :=
          sum_congr rfl fun b _ ↦ by
            rw [codeg]; congr 1; exact sum_congr rfl fun c _ ↦ by ring
      _ = _ := this
      _ = _ := sum_congr rfl fun c _ ↦ by ring
  calc _ = ∑ a, α a * ∑ b, β b * ((1 - p a b) * ∑ c, γ c * ((1 - s a c) * (1 - q b c))) := by
        simp only [mul_sum]
        exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ by ring
    _ = ∑ a, α a * ((1 - deg γ s a) * (1 - deg β p a)) - (∑ a, α a) * ∑ b, β b * deg γ q b
        + ∑ a, α a * ∑ b, β b * (p a b * deg γ q b) + ∑ a, α a * ∑ b, β b * codeg γ s q a b
        - ∑ a, α a * ∑ b, β b * (p a b * codeg γ s q a b) := by
        simp only [e1, e2]
        rw [sum_mul]
        simp only [← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun a _ ↦ by ring
    _ = _ := by
        have e4 : ∑ a, α a * ((1 - deg γ s a) * (1 - deg β p a))
            = ∑ a, α a - ∑ a, α a * deg β p a - ∑ a, α a * deg γ s a
              + ∑ a, α a * (deg β p a * deg γ s a) := by
          simp only [← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun a _ ↦ by ring
        rw [sum_mul_deg, e3, tri_eq_left, e4, hα]
        ring

/-- Three rows with weights and conflicts given by functions: the probability of no conflict
exceeds `2 / 9` by at least the mean losses of the labels, divided by `36`. -/
theorem sum_loss_le (hα : ∀ a, 0 ≤ α a) (hβ : ∀ b, 0 ≤ β b) (hγ : ∀ c, 0 ≤ γ c)
    (hα1 : ∑ a, α a = 1) (hβ1 : ∑ b, β b = 1) (hγ1 : ∑ c, γ c = 1)
    (hp : ∀ a b, p a b = 0 ∨ p a b = 1) (hs : ∀ a c, s a c = 0 ∨ s a c = 1)
    (hq : ∀ b c, q b c = 0 ∨ q b c = 1)
    (hAB : ∀ a b, p a b = 1 → deg β p a + deg γ s a + (deg α (flip p) b + deg γ q b)
      - codeg γ s q a b ≤ 1)
    (hAC : ∀ a c, s a c = 1 → deg β p a + deg γ s a + (deg α (flip s) c + deg β (flip q) c)
      - codeg β p (flip q) a c ≤ 1)
    (hBC : ∀ b c, q b c = 1 → deg α (flip p) b + deg γ q b + (deg α (flip s) c + deg β (flip q) c)
      - codeg α (flip p) (flip s) b c ≤ 1) :
    (∀ a, deg β p a + deg γ s a ≤ 1) ∧ (∀ b, deg α (flip p) b + deg γ q b ≤ 1) ∧
    (∀ c, deg α (flip s) c + deg β (flip q) c ≤ 1) ∧
    ∑ a, α a * loss (deg β p a) (deg γ s a) + ∑ b, β b * loss (deg α (flip p) b) (deg γ q b)
      + ∑ c, γ c * loss (deg α (flip s) c) (deg β (flip q) c) ≤
      36 * ∑ a, ∑ b, ∑ c, α a * β b * γ c * ((1 - p a b) * (1 - s a c) * (1 - q b c)) - 8 := by
  obtain ⟨lA, rA⟩ := row_bound hα hβ hγ hp hs hq hAB hAC
  obtain ⟨lB, rB⟩ : (∀ b, deg α (flip p) b + deg γ q b ≤ 1) ∧
      ∑ b, β b * loss (deg α (flip p) b) (deg γ q b) ≤
      ∑ b, β b * keep (deg α (flip p) b) (deg γ q b)
      + ∑ a, α a * (deg β p a * give (deg β p a + deg γ s a))
      + ∑ c, γ c * (deg β (flip q) c * give (deg β (flip q) c + deg α (flip s) c))
      - 12 * tri β α γ (flip p) q s := by
    refine row_bound (p := flip p) (s := q) (q := s) hβ hα hγ (fun b a ↦ hp a b) hq hs ?_ ?_
    · intro b a h
      have h1 := hAB a b h
      rw [codeg_comm]
      change deg α (flip p) b + deg γ q b + (deg β p a + deg γ s a) - _ ≤ 1
      linarith
    · intro b c h
      linarith [hBC b c h]
  obtain ⟨lC, rC⟩ : (∀ c, deg α (flip s) c + deg β (flip q) c ≤ 1) ∧
      ∑ c, γ c * loss (deg α (flip s) c) (deg β (flip q) c) ≤
      ∑ c, γ c * keep (deg α (flip s) c) (deg β (flip q) c)
      + ∑ a, α a * (deg γ s a * give (deg γ s a + deg β p a))
      + ∑ b, β b * (deg γ q b * give (deg γ q b + deg α (flip p) b))
      - 12 * tri γ α β (flip s) (flip q) p := by
    refine row_bound (p := flip s) (s := flip q) (q := p) hγ hα hβ (fun c a ↦ hs a c)
      (fun c b ↦ hq b c) hp ?_ ?_
    · intro c a h
      have h1 := hAC a c h
      rw [codeg_comm]
      change deg α (flip s) c + deg β (flip q) c + (deg γ s a + deg β p a) - _ ≤ 1
      linarith
    · intro c b h
      have h1 := hBC b c h
      rw [codeg_comm]
      change deg α (flip s) c + deg β (flip q) c + (deg γ q b + deg α (flip p) b) - _ ≤ 1
      linarith
  rw [tri_swap] at rB
  rw [tri_rotate] at rC
  have tA := sum_keep_add_give hα1 (deg β p) (deg γ s)
  have tB := sum_keep_add_give hβ1 (deg α (flip p)) (deg γ q)
  have tC := sum_keep_add_give hγ1 (deg α (flip s)) (deg β (flip q))
  rw [sum_deg] at tB tC
  rw [sum_deg] at tC
  refine ⟨lA, lB, lC, ?_⟩
  rw [sum_no_conflict hα1 hβ1 hγ1]
  linarith

/-! ### Graphs -/

section Graph

variable {L : Fin 3 → Type*} (G : SimpleGraph (Σ i, L i))

open scoped Classical in
/-- The conflicts between the rows `i` and `j` as a function with values `0` and `1`. -/
noncomputable def conflict (i j : Fin 3) (a : L i) (b : L j) : ℝ :=
  if G.Adj ⟨i, a⟩ ⟨j, b⟩ then 1 else 0

variable {G}

theorem conflict_eq (i j : Fin 3) (a : L i) (b : L j) :
    conflict G i j a b = 0 ∨ conflict G i j a b = 1 := by
  unfold conflict; split_ifs <;> simp

theorem conflict_eq_one {i j : Fin 3} {a : L i} {b : L j} :
    conflict G i j a b = 1 ↔ G.Adj ⟨i, a⟩ ⟨j, b⟩ := by
  unfold conflict; split_ifs with h <;> simp [h]

open scoped Classical in
theorem flip_conflict (i j : Fin 3) : flip (conflict G i j) = conflict G j i := by
  funext b a
  change conflict G i j a b = conflict G j i b a
  unfold conflict
  exact if_congr (G.adj_comm _ _) rfl rfl

theorem sum_rows {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin 3 → ℝ) :
    ∑ m, f m = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | (simp; done)
    | (simp; ring)

variable [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ}

open scoped Classical in
/-- The mass of the labels in conflict with an end of a conflict between the rows `i` and `j`,
where `k` is the third row. -/
theorem sum_union {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : L i) (b : L j) :
    (∑ x with (x.1 ≠ i ∧ G.Adj ⟨i, a⟩ x) ∨ (x.1 ≠ j ∧ G.Adj ⟨j, b⟩ x), w x)
      = deg (fun l ↦ w ⟨j, l⟩) (conflict G i j) a + deg (fun l ↦ w ⟨k, l⟩) (conflict G i k) a
        + (deg (fun l ↦ w ⟨i, l⟩) (conflict G j i) b + deg (fun l ↦ w ⟨k, l⟩) (conflict G j k) b)
        - codeg (fun l ↦ w ⟨k, l⟩) (conflict G i k) (conflict G j k) a b := by
  rw [sum_filter, Fintype.sum_sigma, sum_rows hij hik hjk]
  have ei : ∑ l, (if ((⟨i, l⟩ : Σ i, L i).1 ≠ i ∧ G.Adj ⟨i, a⟩ ⟨i, l⟩) ∨
      ((⟨i, l⟩ : Σ i, L i).1 ≠ j ∧ G.Adj ⟨j, b⟩ ⟨i, l⟩) then w ⟨i, l⟩ else 0)
      = deg (fun l ↦ w ⟨i, l⟩) (conflict G j i) b :=
    sum_congr rfl fun l _ ↦ by simp [conflict, hij]
  have ej : ∑ l, (if ((⟨j, l⟩ : Σ i, L i).1 ≠ i ∧ G.Adj ⟨i, a⟩ ⟨j, l⟩) ∨
      ((⟨j, l⟩ : Σ i, L i).1 ≠ j ∧ G.Adj ⟨j, b⟩ ⟨j, l⟩) then w ⟨j, l⟩ else 0)
      = deg (fun l ↦ w ⟨j, l⟩) (conflict G i j) a :=
    sum_congr rfl fun l _ ↦ by simp [conflict, hij.symm]
  have ek : ∑ l, (if ((⟨k, l⟩ : Σ i, L i).1 ≠ i ∧ G.Adj ⟨i, a⟩ ⟨k, l⟩) ∨
      ((⟨k, l⟩ : Σ i, L i).1 ≠ j ∧ G.Adj ⟨j, b⟩ ⟨k, l⟩) then w ⟨k, l⟩ else 0)
      = deg (fun l ↦ w ⟨k, l⟩) (conflict G i k) a + deg (fun l ↦ w ⟨k, l⟩) (conflict G j k) b
        - codeg (fun l ↦ w ⟨k, l⟩) (conflict G i k) (conflict G j k) a b := by
    simp only [deg, codeg, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    by_cases h1 : G.Adj ⟨i, a⟩ ⟨k, l⟩ <;> by_cases h2 : G.Adj ⟨j, b⟩ ⟨k, l⟩ <;>
      simp [conflict, hik.symm, hjk.symm, h1, h2]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) ei ej) ek).trans (by ring)

omit [∀ i, Fintype (L i)] in
/-- Three labels of different rows without conflict. -/
theorem independent_iff (x : ∀ i, L i) : (∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩) ↔
    ¬ G.Adj ⟨0, x 0⟩ ⟨1, x 1⟩ ∧ ¬ G.Adj ⟨0, x 0⟩ ⟨2, x 2⟩ ∧ ¬ G.Adj ⟨1, x 1⟩ ⟨2, x 2⟩ := by
  refine ⟨fun h ↦ ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩, ?_⟩
  rintro ⟨h1, h2, h3⟩ i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact h1
    | exact h2
    | exact h3
    | exact fun h ↦ h1 h.symm
    | exact fun h ↦ h2 h.symm
    | exact fun h ↦ h3 h.symm

open scoped Classical in
theorem sum_independent :
    (∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩)
      = ∑ a, ∑ b, ∑ c, w ⟨0, a⟩ * w ⟨1, b⟩ * w ⟨2, c⟩ *
        ((1 - conflict G 0 1 a b) * (1 - conflict G 0 2 a c) * (1 - conflict G 1 2 b c)) := by
  let e : (∀ i, L i) ≃ L 0 × L 1 × L 2 :=
    { toFun := fun x ↦ (x 0, x 1, x 2)
      invFun := fun t i ↦ match i with
        | 0 => t.1
        | 1 => t.2.1
        | 2 => t.2.2
      left_inv := fun x ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun t ↦ rfl }
  rw [sum_filter, Fintype.sum_equiv e _ (fun t ↦ w ⟨0, t.1⟩ * w ⟨1, t.2.1⟩ * w ⟨2, t.2.2⟩ *
    ((1 - conflict G 0 1 t.1 t.2.1) * (1 - conflict G 0 2 t.1 t.2.2) *
      (1 - conflict G 1 2 t.2.1 t.2.2)))]
  · simp only [Fintype.sum_prod_type]
  · intro x
    change _ = w ⟨0, x 0⟩ * w ⟨1, x 1⟩ * w ⟨2, x 2⟩ * ((1 - conflict G 0 1 (x 0) (x 1)) *
      (1 - conflict G 0 2 (x 0) (x 2)) * (1 - conflict G 1 2 (x 1) (x 2)))
    simp only [independent_iff, Fin.prod_univ_three, conflict]
    by_cases h1 : G.Adj ⟨0, x 0⟩ ⟨1, x 1⟩ <;> by_cases h2 : G.Adj ⟨0, x 0⟩ ⟨2, x 2⟩ <;>
      by_cases h3 : G.Adj ⟨1, x 1⟩ ⟨2, x 2⟩ <;> simp [h1, h2, h3]

open scoped Classical in
/-- `sum_loss_le` for a graph. -/
theorem graph_loss_le (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x), w x ≤ 1) :
    (∀ a, deg (fun l ↦ w ⟨1, l⟩) (conflict G 0 1) a
      + deg (fun l ↦ w ⟨2, l⟩) (conflict G 0 2) a ≤ 1) ∧
    (∀ b, deg (fun l ↦ w ⟨0, l⟩) (conflict G 1 0) b
      + deg (fun l ↦ w ⟨2, l⟩) (conflict G 1 2) b ≤ 1) ∧
    (∀ c, deg (fun l ↦ w ⟨0, l⟩) (conflict G 2 0) c
      + deg (fun l ↦ w ⟨1, l⟩) (conflict G 2 1) c ≤ 1) ∧
    ∑ a, w ⟨0, a⟩ * loss (deg (fun l ↦ w ⟨1, l⟩) (conflict G 0 1) a)
        (deg (fun l ↦ w ⟨2, l⟩) (conflict G 0 2) a)
      + ∑ b, w ⟨1, b⟩ * loss (deg (fun l ↦ w ⟨0, l⟩) (conflict G 1 0) b)
        (deg (fun l ↦ w ⟨2, l⟩) (conflict G 1 2) b)
      + ∑ c, w ⟨2, c⟩ * loss (deg (fun l ↦ w ⟨0, l⟩) (conflict G 2 0) c)
        (deg (fun l ↦ w ⟨1, l⟩) (conflict G 2 1) c) ≤
      36 * (∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩) - 8 := by
  have main := sum_loss_le (α := fun a ↦ w ⟨0, a⟩) (β := fun b ↦ w ⟨1, b⟩)
    (γ := fun c ↦ w ⟨2, c⟩) (p := conflict G 0 1) (s := conflict G 0 2) (q := conflict G 1 2)
    (fun _ ↦ nonneg _) (fun _ ↦ nonneg _) (fun _ ↦ nonneg _) (total 0) (total 1) (total 2)
    (conflict_eq 0 1) (conflict_eq 0 2) (conflict_eq 1 2)
  simp only [flip_conflict] at main
  rw [sum_independent]
  refine main (fun a b h ↦ ?_) (fun a c h ↦ ?_) fun b c h ↦ ?_
  · have := (sum_union (w := w) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
      a b).symm.trans_le (union ⟨0, a⟩ ⟨1, b⟩ (by simp) (conflict_eq_one.mp h))
    linarith
  · have := (sum_union (w := w) (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
      a c).symm.trans_le (union ⟨0, a⟩ ⟨2, c⟩ (by simp) (conflict_eq_one.mp h))
    linarith
  · have := (sum_union (w := w) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
      b c).symm.trans_le (union ⟨1, b⟩ ⟨2, c⟩ (by simp) (conflict_eq_one.mp h))
    linarith

theorem mean_loss_nonneg (nonneg : ∀ v, 0 ≤ w v) {i j k : Fin 3}
    (h : ∀ a, deg (fun l ↦ w ⟨j, l⟩) (conflict G i j) a
      + deg (fun l ↦ w ⟨k, l⟩) (conflict G i k) a ≤ 1) (a : L i) :
    0 ≤ w ⟨i, a⟩ * loss (deg (fun l ↦ w ⟨j, l⟩) (conflict G i j) a)
      (deg (fun l ↦ w ⟨k, l⟩) (conflict G i k) a) :=
  mul_nonneg (nonneg _) (loss_nonneg (deg_nonneg (fun _ ↦ nonneg _) (conflict_eq i j) a)
    (deg_nonneg (fun _ ↦ nonneg _) (conflict_eq i k) a) (h a))

open scoped Classical in
/-- **Three weighted rows.** If the labels in conflict with an end of a conflict always have total
mass at most `1`, then random independent choices have no conflict with probability at least
`2 / 9`. -/
theorem two_ninths_le (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x), w x ≤ 1) :
    2 / 9 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  obtain ⟨hA, hB, hC, h⟩ := graph_loss_le nonneg total union
  have h0 := sum_nonneg fun a (_ : a ∈ univ) ↦ mean_loss_nonneg nonneg hA a
  have h1 := sum_nonneg fun a (_ : a ∈ univ) ↦ mean_loss_nonneg nonneg hB a
  have h2 := sum_nonneg fun a (_ : a ∈ univ) ↦ mean_loss_nonneg nonneg hC a
  linarith

end Graph

/-- **Three rows of `r` labels.** -/
theorem two_mul_pow_le_count {L : Fin 3 → Type*} [∀ i, Finite (L i)] (r : ℕ)
    (size : ∀ i, Nat.card (L i) = r) (G : SimpleGraph (Σ i, L i))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {x | (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x)}.ncard ≤ r) :
    2 * r ^ 3 ≤ 9 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have := fun i ↦ Fintype.ofFinite (L i)
  have main := two_ninths_le (G := G) (w := fun _ ↦ (1 / r : ℝ))
    (fun _ ↦ div_nonneg zero_le_one hr'.le)
    (fun i ↦ by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card, size]
      field_simp)
    (fun u v h1 h2 ↦ by
      have h := union u v h1 h2
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h
      simp only [sum_const, nsmul_eq_mul]
      rw [mul_one_div, div_le_one hr']
      exact_mod_cast (by convert h))
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  simp only [prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul] at main
  rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)] at main
  have h : (2 * r ^ 3 : ℝ) ≤ 9 * #{x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩} := by
    linarith
  exact_mod_cast h

end ThreeRows

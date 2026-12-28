module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Three sets of labels

Three finite sets of labels with masses `x, y, z ≤ 2` and conflicts between labels of different
sets. The neighbours of each label have total mass at most one. Then the triples without a
conflict have mass at least `(x + y + z - 4) / 2`.
-/

namespace MoreTransversals

open Finset

/-! ### Inequalities for real numbers -/

/-- The case `z ≤ 1`, for one label of the smallest set. -/
theorem case_a {a b p q m : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hab : 1 ≤ a + b) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpq : p + q ≤ 1) (h1 : (1 + a - p) * (b - q) ≤ m)
    (h2 : (1 + b - q) * (a - p) ≤ m) : (a + b - 1) / 2 ≤ m := by
  rcases le_total (a - p) (b - q) with h | h
  · nlinarith [mul_nonneg (by linarith : 0 ≤ b - q - (a - p)) (by linarith : 0 ≤ 1 - (b - q)),
      mul_nonneg (by linarith : 0 ≤ a + b - 1) (by linarith : 0 ≤ 1 - (b - q)),
      mul_nonneg (by linarith : 0 ≤ 1 - p - q) (by linarith : 0 ≤ b - q), sq_nonneg (a + b - 1)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ a - p - (b - q)) (by linarith : 0 ≤ 1 - (a - p)),
      mul_nonneg (by linarith : 0 ≤ a + b - 1) (by linarith : 0 ≤ 1 - (a - p)),
      mul_nonneg (by linarith : 0 ≤ 1 - p - q) (by linarith : 0 ≤ a - p), sq_nonneg (a + b - 1)]

/-- A concave function on an interval is at least the smaller of its values at the ends. -/
theorem concave_ge {D₀ D D₁ m e : ℝ} (h0 : D₀ ≤ D) (h1 : D ≤ D₁) (h2 : m ≤ e + D₀ - D₀ ^ 2)
    (h3 : m ≤ e + D₁ - D₁ ^ 2) : m ≤ e + D - D ^ 2 := by
  rcases h0.eq_or_lt with rfl | h0
  · exact h2
  have : 0 < D₁ - D₀ := by linarith
  refine le_of_mul_le_mul_right ?_ this
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ D₁ - D),
    mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ D - D₀),
    mul_nonneg (mul_nonneg (by linarith : 0 ≤ D₁ - D) (by linarith : 0 ≤ D - D₀)) this.le]

/-- The second case, for one label of the smallest set. Here `r` is its slack and `k` belongs to
the mass of the conflicts between the other two sets. -/
theorem case_b_label {a b c k r D m : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    (habc : 1 < a + b + c) (hk0 : -(1 / 2) ≤ k) (hk1 : k ≤ c / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hD0 : 0 ≤ D) (hD : D ≤ (1 + a - b - r) / 2)
    (h1 : r * (a + b) / 2 + r ^ 2 / 4 + D - D ^ 2 ≤ m)
    (h2 : r * (1 + a + b) / 2 + r ^ 2 / 4 + k - D ^ 2 ≤ m) :
    (1 - r) * (k * (1 - k)) + r * (7 / 12) ≤ m := by
  -- the values at the two ends
  have l1 : (1 - r) * (k * (1 - k)) + r * (7 / 12) ≤ k - k ^ 2 + r * ((1 + a + b) / 2 - k) := by
    have : 7 / 12 ≤ (1 + a + b) / 2 - k ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hr0]
  have hd : 0 ≤ a - b := by linarith
  have hd1 : a - b ≤ 1 - c := by linarith
  have l2 : (1 - r) * (k * (1 - k)) + r * (7 / 12) ≤ (1 - (a - b) ^ 2) / 4 + a * r := by
    have e1 : k * (1 - k) ≤ (1 - (a - b) ^ 2) / 4 := by
      have : k * (1 - k) ≤ c / 2 - c ^ 2 / 4 := by nlinarith
      nlinarith
    have e2 : 7 / 12 ≤ (1 - (a - b) ^ 2) / 4 + a := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ 1 - r),
      mul_le_mul_of_nonneg_left e2 hr0]
  rcases le_total D (k + r / 2) with h | h
  · refine l1.trans (le_trans ?_ h2)
    nlinarith [mul_nonneg hD0 (by linarith : 0 ≤ k + r / 2 - D)]
  · refine le_trans ?_ h1
    have end1 : (1 - r) * (k * (1 - k)) + r * (7 / 12) ≤
        (r * (a + b) / 2 + r ^ 2 / 4) + (1 + a - b - r) / 2 - ((1 + a - b - r) / 2) ^ 2 := by
      refine l2.trans (le_of_eq ?_)
      ring
    rcases le_total 0 (k + r / 2) with h0 | h0
    · refine concave_ge h hD ?_ end1
      refine l1.trans (le_of_eq ?_)
      ring
    · refine concave_ge hD0 hD ?_ end1
      refine l1.trans ?_
      nlinarith

/-- The bound of the second case, after the mean over the smallest set. -/
theorem case_b_end {a b c t : ℝ} (hc : 0 < c) (hS : 0 ≤ a + b + c - 1)
    (hB : 2 * c ^ 2 ≤ (a + b + c - 1) * (1 + c)) (ht0 : 0 ≤ t) :
    (a + b + c - 1) / 2 ≤ (1 + c) * ((1 + a + b) ^ 2 / 4 - (1 + a + b) / 2 +
      ((1 - t) * ((c - (1 + c) * t) / 2 * (1 - (c - (1 + c) * t) / 2)) + t * (7 / 12))) := by
  have e : c / 2 - c ^ 2 / 4 ≤
      (1 - t) * ((c - (1 + c) * t) / 2 * (1 - (c - (1 + c) * t) / 2)) + t * (7 / 12) := by
    have : (1 - t) * ((c - (1 + c) * t) / 2 * (1 - (c - (1 + c) * t) / 2)) + t * (7 / 12) -
        (c / 2 - c ^ 2 / 4) =
        t / 4 * ((3 * c - 1 - 3 / 2 * (1 + c) * t) ^ 2 / 3 + (1 + c) ^ 2 * t ^ 2 / 4) := by ring
    have h2 : 0 ≤ t / 4 * ((3 * c - 1 - 3 / 2 * (1 + c) * t) ^ 2 / 3 +
      (1 + c) ^ 2 * t ^ 2 / 4) := by positivity
    linarith
  have h1 := mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ 1 + c)
  nlinarith [mul_nonneg hS (by linarith : 0 ≤ (a + b + c - 1) * (1 + c) - 2 * c ^ 2)]

/-- The third case, for one label. The other two sets have masses `1 + a` and `1 + b`. -/
theorem case_c_label {a b o p q r k m : ℝ} (hb : 0 ≤ b) (hoa : a + o ≤ 1)
    (hob : b + o ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (e : p + q + r = 1)
    (hk : 0 ≤ k) (hm : 0 ≤ m) (h1 : (1 + b - q) * (a - p) ≤ m) (h2 : (1 + a - p) * (b - q) ≤ m)
    {B : ℝ} (hB1 : B ≤ k * (a * b)) (hB2 : B ≤ a * (1 - a)) (hB3 : B ≤ b * (1 - b))
    (ha : 0 ≤ a) : B ≤ p * q + k * m + r / 2 * (1 + a + b - o) := by
  have ra : r * a ≤ r / 2 * (1 + a + b - o) := by nlinarith
  have rb : r * b ≤ r / 2 * (1 + a + b - o) := by nlinarith
  have side {a b p q : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hpa : p ≤ a) (hr : 0 ≤ r)
      (e : p + q + r = 1) (hk : 0 ≤ k) (h1 : (1 + b - q) * (a - p) ≤ m)
      (hB1 : B ≤ k * (a * b)) (hB2 : B ≤ a * (1 - a)) : B ≤ p * q + k * m + r * a := by
    have h3 : B ≤ p * (1 - p) + k * ((b + p) * (a - p)) := by
      rcases ha.eq_or_lt with rfl | ha0
      · have : p = 0 := le_antisymm hpa hp
        subst this
        nlinarith
      refine le_of_mul_le_mul_right ?_ ha0
      nlinarith [mul_le_mul_of_nonneg_left hB1 (by linarith : 0 ≤ a - p),
        mul_le_mul_of_nonneg_left hB2 hp,
        mul_nonneg (mul_nonneg hp (by linarith : 0 ≤ a - p)) ha,
        mul_nonneg (mul_nonneg (mul_nonneg hk hp) (by linarith : 0 ≤ a - p)) ha]
    have h4 : k * ((b + p) * (a - p)) ≤ k * m := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h1) hk
      nlinarith [mul_nonneg hr (by linarith : 0 ≤ a - p)]
    nlinarith [mul_nonneg hr (by linarith : 0 ≤ a - p)]
  rcases le_total p a with h | h
  · linarith [side ha hp h hr e hk h1 hB1 hB2]
  rcases le_total q b with h' | h'
  · have := side (a := b) (b := a) (p := q) (q := p) hb hq h' hr (by linarith) hk h2
      (by linarith [mul_comm a b]) hB3
    linarith [mul_comm p q]
  · have : 0 ≤ k * m := mul_nonneg hk hm
    -- `p q` on the line `p + q = 1 - r`
    have h5 : min (a * (1 - r - a)) (b * (1 - r - b)) ≤ p * q := by
      have hq' : q = 1 - r - p := by linarith
      subst hq'
      rcases le_total p (1 - r - p) with h6 | h6
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)
    rcases min_le_iff.1 h5 with h6 | h6 <;> nlinarith

/-- The end of the third case, for the two extreme values of `b`. Here `n = a + b`. -/
theorem case_c_ends {c S : ℝ} (hc : 0 < c) (hS : 0 < S) (hC : S * (1 + c) < 2 * c ^ 2)
    (hn : 3 * c - 1 ≤ S) (hc1 : c < 1 / 2) :
    0 ≤ (1 + S - c) ^ 2 * c - S * c - S * c * ((1 + S - c) / 2) + S ^ 2 / 2 -
        S * (1 - c) / (1 + S - c) ∧
      0 ≤ c ^ 2 * (3 * (1 + S - c) - 2 * c) - S * c - S * c ^ 2 + S ^ 2 / 2 -
        S * (1 - c) / (2 * (1 + S - 2 * c)) := by
  have hSc : S < c := by nlinarith
  have hR : 0 < 1 - 2 * c - c ^ 2 := by nlinarith
  constructor
  · rw [le_sub_iff_add_le, zero_add, div_le_iff₀ (by linarith)]
    have : ((1 + S - c) ^ 2 * c - S * c - S * c * ((1 + S - c) / 2) + S ^ 2 / 2) * (1 + S - c) -
        S * (1 - c) =
        (c - S) * (2 - 2 * c + S) / 2 * (1 - 2 * c - c ^ 2 + (2 * c ^ 2 - S * (1 + c))) := by ring
    have h2 : 0 ≤ (c - S) * (2 - 2 * c + S) / 2 *
        (1 - 2 * c - c ^ 2 + (2 * c ^ 2 - S * (1 + c))) :=
      mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two) (by linarith)
    linarith
  · have h1 : S * (1 - c) / (2 * (1 + S - 2 * c)) ≤ S / 2 * (1 + (c - S) / c) := by
      have e : 0 < 1 + S - 2 * c := by linarith
      have : S * (1 - c) / (2 * (1 + S - 2 * c)) = S / 2 * (1 + (c - S) / (1 + S - 2 * c)) := by
        have h : 1 + (c - S) / (1 + S - 2 * c) = (1 - c) / (1 + S - 2 * c) := by
          rw [eq_div_iff e.ne', add_mul, div_mul_cancel₀ _ e.ne']; ring
        rw [h, div_mul_div_comm]
      rw [this]
      have h0 : 0 ≤ c - S := by linarith
      have h1 : c ≤ 1 + S - 2 * c := by linarith
      gcongr
    refine le_trans ?_ (sub_le_sub_left h1 _)
    have h3 : c ^ 2 * (3 * (1 + S - c) - 2 * c) - S * c - S * c ^ 2 + S ^ 2 / 2 -
        S / 2 * (1 + (c - S) / c) = (c ^ 2 * (1 - 2 * c - c ^ 2) +
          (1 + c) * (1 - 2 * c) * (2 * c ^ 2 - S * (1 + c)) +
          (2 * c ^ 2 - S * (1 + c)) ^ 2 / (2 * c)) / (1 + c) := by
      field_simp
      ring
    rw [h3]
    have : 0 ≤ 2 * c ^ 2 - S * (1 + c) := by linarith
    have : 0 ≤ 1 - 2 * c := by linarith
    positivity

theorem case_c_end {a b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hS : 0 < a + b + c - 1) (hC : (a + b + c - 1) * (1 + c) < 2 * c ^ 2) (hc1 : c ≤ 1) :
    (3 * a + (b - (a + b + c - 1))) * (a + b + c - 1) ≤ 2 * a *
      ((a + b + c - 1) * (1 - c - b * c) + (a + b + c - 1) ^ 2 / 2 + b * c * (3 * a + b)) := by
  obtain ⟨S, hSe⟩ : ∃ S, S = a + b + c - 1 := ⟨_, rfl⟩
  rw [← hSe] at hS hC ⊢
  have hSc : S < c := by nlinarith
  have ha : 0 < a := by linarith
  have hR : 0 < 1 - 2 * c - c ^ 2 := by nlinarith
  obtain ⟨h1, h2⟩ := case_c_ends hc hS hC (by linarith) (by nlinarith)
  obtain ⟨n, hn⟩ : ∃ n, n = 1 + S - c := ⟨_, rfl⟩
  have en : a = n - b := by linarith
  have hn2 : 0 < n - c := by linarith
  have hn0 : 0 < n := by linarith
  rw [show 1 + S - 2 * c = n - c by linarith, ← hn] at h2
  rw [← hn] at h1
  -- the reciprocal of `a` lies below its chord
  have hinv : S * (1 - c) / (2 * a) * (n / 2 - c) ≤
      (n / 2 - b) * (S * (1 - c) / (2 * (n - c))) + (b - c) * (S * (1 - c) / n) := by
    have e : (n / 2 - b) * (S * (1 - c) / (2 * (n - c))) + (b - c) * (S * (1 - c) / n) -
        S * (1 - c) / (2 * a) * (n / 2 - c) =
        S * (1 - c) * (n / 2 - b) * (b - c) * (n / 2 - c) / (n * (n - c) * a) := by
      rw [en] at ha ⊢
      field_simp
      ring
    have : 0 ≤ S * (1 - c) * (n / 2 - b) * (b - c) * (n / 2 - c) / (n * (n - c) * a) := by
      have h3 : 0 ≤ 1 - c := by linarith
      have h4 : 0 ≤ n / 2 - b := by linarith
      have h5 : 0 ≤ b - c := by linarith
      have h6 : 0 ≤ n / 2 - c := by linarith
      positivity
    linarith
  have key : 0 ≤ b * c * (3 * n - 2 * b) - S * c - S * c * b + S ^ 2 / 2 -
      S * (1 - c) / (2 * a) := by
    rcases (by linarith : c ≤ n / 2).eq_or_lt with h3 | h3
    · have hb : b = c := by linarith
      have ha' : a = n - c := by linarith
      rw [ha', hb]
      linarith
    · refine le_of_mul_le_mul_right ?_ (by linarith : 0 < n / 2 - c)
      nlinarith [mul_nonneg (by linarith : 0 ≤ n / 2 - b) h2,
        mul_nonneg (by linarith : 0 ≤ b - c) h1,
        mul_nonneg (mul_nonneg (mul_nonneg hc.le (by linarith : 0 ≤ n / 2 - b))
          (by linarith : 0 ≤ b - c))
          (by linarith : 0 ≤ n / 2 - c)]
  have h4 := mul_nonneg (by linarith : 0 ≤ 2 * a) key
  have h5 : 2 * a * (S * (1 - c) / (2 * a)) = S * (1 - c) := by field_simp
  have h6 : 1 - c = a + b - S := by linarith
  have h7 : n = a + b := by linarith
  rw [mul_sub, h5, h7] at h4
  nlinarith

/-! ### The statement -/

/-- Three finite sets of labels with masses. The numbers `f`, `g`, `h` say how strong the conflicts
are: `1` for a conflict and `0` for none, but any numbers between are allowed. The neighbours of
each label have total mass at most one. -/
structure Three (α β γ : Type*) [Fintype α] [Fintype β] [Fintype γ] where
  a : α → ℝ
  b : β → ℝ
  c : γ → ℝ
  f : α → β → ℝ
  g : α → γ → ℝ
  h : β → γ → ℝ
  a0 : ∀ x, 0 ≤ a x
  b0 : ∀ y, 0 ≤ b y
  c0 : ∀ z, 0 ≤ c z
  f0 : ∀ x y, 0 ≤ f x y
  g0 : ∀ x z, 0 ≤ g x z
  h0 : ∀ y z, 0 ≤ h y z
  f1 : ∀ x y, f x y ≤ 1
  g1 : ∀ x z, g x z ≤ 1
  h1 : ∀ y z, h y z ≤ 1
  da : ∀ x, ∑ y, b y * f x y + ∑ z, c z * g x z ≤ 1
  db : ∀ y, ∑ x, a x * f x y + ∑ z, c z * h y z ≤ 1
  dc : ∀ z, ∑ x, a x * g x z + ∑ y, b y * h y z ≤ 1

namespace Three

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- The mass of the triples without a conflict. -/
def mass (T : Three α β γ) : ℝ :=
  ∑ x, ∑ y, ∑ z, T.a x * T.b y * T.c z * ((1 - T.f x y) * (1 - T.g x z) * (1 - T.h y z))

/-- Exchange the first two sets. -/
def swap (T : Three α β γ) : Three β α γ where
  a := T.b
  b := T.a
  c := T.c
  f y x := T.f x y
  g := T.h
  h := T.g
  a0 := T.b0
  b0 := T.a0
  c0 := T.c0
  f0 _ _ := T.f0 _ _
  g0 := T.h0
  h0 := T.g0
  f1 _ _ := T.f1 _ _
  g1 := T.h1
  h1 := T.g1
  da := T.db
  db := T.da
  dc z := by rw [add_comm]; exact T.dc z

/-- Exchange the last two sets. -/
def swap' (T : Three α β γ) : Three α γ β where
  a := T.a
  b := T.c
  c := T.b
  f := T.g
  g := T.f
  h z y := T.h y z
  a0 := T.a0
  b0 := T.c0
  c0 := T.b0
  f0 := T.g0
  g0 := T.f0
  h0 _ _ := T.h0 _ _
  f1 := T.g1
  g1 := T.f1
  h1 _ _ := T.h1 _ _
  da x := by rw [add_comm]; exact T.da x
  db := T.dc
  dc := T.db

theorem mass_swap (T : Three α β γ) : T.swap.mass = T.mass := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
  simp only [swap]
  ring

theorem mass_swap' (T : Three α β γ) : T.swap'.mass = T.mass := by
  unfold mass
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
  simp only [swap']
  ring

theorem mass_nonneg (T : Three α β γ) : 0 ≤ T.mass := by
  refine sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ sum_nonneg fun z _ ↦ ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (T.a0 x) (T.b0 y)) (T.c0 z))
    (mul_nonneg (mul_nonneg (sub_nonneg.2 (T.f1 x y)) (sub_nonneg.2 (T.g1 x z)))
      (sub_nonneg.2 (T.h1 y z)))

/-- The mass of the pairs that complete a label of the last set. -/
def pairs (T : Three α β γ) (z : γ) : ℝ :=
  ∑ x, ∑ y, (T.a x * (1 - T.g x z)) * (T.b y * (1 - T.h y z)) * (1 - T.f x y)

theorem mass_eq (T : Three α β γ) : T.mass = ∑ z, T.c z * T.pairs z := by
  have e1 : T.mass = ∑ x, ∑ z, ∑ y,
      T.a x * T.b y * T.c z * ((1 - T.f x y) * (1 - T.g x z) * (1 - T.h y z)) :=
    sum_congr rfl fun x _ ↦ sum_comm
  rw [e1, sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  simp only [pairs, mul_sum]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring

end Three

/-- A bound for two sets. -/
theorem two_sets {α β : Type*} [Fintype α] [Fintype β] {A : α → ℝ} {B b : β → ℝ}
    {f : α → β → ℝ} (hA : ∀ x, 0 ≤ A x) (hB : ∀ y, B y ≤ b y) (hf : ∀ x y, 0 ≤ f x y)
    (hd : ∀ x, ∑ y, b y * f x y ≤ 1) :
    (∑ x, A x) * (∑ y, B y - 1) ≤ ∑ x, ∑ y, A x * B y * (1 - f x y) := by
  rw [sum_mul]
  refine sum_le_sum fun x _ ↦ ?_
  have e : ∑ y, A x * B y * (1 - f x y) = A x * (∑ y, B y - ∑ y, B y * f x y) := by
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  rw [e]
  have : ∑ y, B y * f x y ≤ 1 :=
    (sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hB y) (hf x y)).trans (hd x)
  exact mul_le_mul_of_nonneg_left (by linarith) (hA x)

namespace Three

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (T : Three α β γ)

/-- The masses of the neighbours of a label of the last set. -/
def p (z : γ) : ℝ := ∑ x, T.a x * T.g x z
def q (z : γ) : ℝ := ∑ y, T.b y * T.h y z

theorem p_nonneg (z : γ) : 0 ≤ T.p z := sum_nonneg fun x _ ↦ mul_nonneg (T.a0 x) (T.g0 x z)
theorem q_nonneg (z : γ) : 0 ≤ T.q z := sum_nonneg fun y _ ↦ mul_nonneg (T.b0 y) (T.h0 y z)
theorem p_add_q (z : γ) : T.p z + T.q z ≤ 1 := T.dc z

theorem sum_a (z : γ) : ∑ x, T.a x * (1 - T.g x z) = ∑ x, T.a x - T.p z := by
  simp only [mul_sub, mul_one, sum_sub_distrib, p]

theorem sum_b (z : γ) : ∑ y, T.b y * (1 - T.h y z) = ∑ y, T.b y - T.q z := by
  simp only [mul_sub, mul_one, sum_sub_distrib, q]

theorem pairs_nonneg (z : γ) : 0 ≤ T.pairs z := by
  refine sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (T.a0 x) (sub_nonneg.2 (T.g1 x z)))
    (mul_nonneg (T.b0 y) (sub_nonneg.2 (T.h1 y z)))) (sub_nonneg.2 (T.f1 x y))

theorem pairs_ge_left (z : γ) :
    (∑ x, T.a x - T.p z) * (∑ y, T.b y - T.q z - 1) ≤ T.pairs z := by
  rw [← sum_a, ← sum_b]
  refine two_sets (b := T.b) (fun x ↦ mul_nonneg (T.a0 x) (sub_nonneg.2 (T.g1 x z)))
    (fun y ↦ ?_) T.f0 fun x ↦ ?_
  · nlinarith [T.b0 y, T.h0 y z]
  · have := T.da x
    have : 0 ≤ ∑ z, T.c z * T.g x z := sum_nonneg fun z _ ↦ mul_nonneg (T.c0 z) (T.g0 x z)
    linarith

theorem pairs_swap (z : γ) : T.swap.pairs z = T.pairs z := by
  unfold pairs
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by simp only [swap]; ring

theorem pairs_ge_right (z : γ) :
    (∑ y, T.b y - T.q z) * (∑ x, T.a x - T.p z - 1) ≤ T.pairs z := by
  rw [← pairs_swap]
  exact T.swap.pairs_ge_left z

/-- The mass of the conflicts between the first two sets. -/
def fm : ℝ := ∑ x, ∑ y, T.a x * T.b y * T.f x y

theorem pairs_ge_fm (z : γ) :
    (∑ x, T.a x - T.p z) * (∑ y, T.b y - T.q z) - T.fm ≤ T.pairs z := by
  rw [← sum_a, ← sum_b, sum_mul_sum, fm, ← sum_sub_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun y _ ↦ ?_
  have h1 : T.a x * (1 - T.g x z) * (T.b y * (1 - T.h y z)) ≤ T.a x * T.b y := by
    have := T.a0 x; have := T.b0 y; have := T.g0 x z; have := T.h0 y z
    have := T.g1 x z; have := T.h1 y z
    exact mul_le_mul (by nlinarith) (by nlinarith) (mul_nonneg ‹_› (by linarith)) ‹_›
  nlinarith [mul_le_mul_of_nonneg_right h1 (T.f0 x y)]

theorem fm_nonneg : 0 ≤ T.fm :=
  sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ mul_nonneg (mul_nonneg (T.a0 x) (T.b0 y)) (T.f0 x y)

/-- The sum of the degrees over the first two sets. -/
theorem fm_le : 2 * T.fm + ∑ z, T.c z * (T.p z + T.q z) ≤ ∑ x, T.a x + ∑ y, T.b y := by
  have h1 : T.fm + ∑ z, T.c z * T.p z ≤ ∑ x, T.a x := by
    have e : T.fm + ∑ z, T.c z * T.p z =
        ∑ x, T.a x * (∑ y, T.b y * T.f x y + ∑ z, T.c z * T.g x z) := by
      simp only [fm, p, mul_add, sum_add_distrib, mul_sum]
      congr 1
      · exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
      · rw [sum_comm]
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
    rw [e]
    exact sum_le_sum fun x _ ↦ mul_le_of_le_one_right (T.a0 x) (T.da x)
  have h2 : T.fm + ∑ z, T.c z * T.q z ≤ ∑ y, T.b y := by
    have e : T.fm + ∑ z, T.c z * T.q z =
        ∑ y, T.b y * (∑ x, T.a x * T.f x y + ∑ z, T.c z * T.h y z) := by
      simp only [fm, q, mul_add, sum_add_distrib, mul_sum]
      congr 1
      · rw [sum_comm]
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
      · rw [sum_comm]
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
    rw [e]
    exact sum_le_sum fun x _ ↦ mul_le_of_le_one_right (T.b0 x) (T.db x)
  simp only [mul_add, sum_add_distrib]
  linarith

/-- The first two cases for one label of the last set. -/
theorem label_b {a b c t : ℝ} (ha : ∑ x, T.a x = 1 + a) (hb : ∑ y, T.b y = 1 + b)
    (hz : ∑ z, T.c z = 1 + c) (ht : ∑ z, T.c z * (1 - T.p z - T.q z) = (1 + c) * t)
    (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) (habc : 1 < a + b + c)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z : γ) :
    (1 + a + b) ^ 2 / 4 - (1 + a + b) / 2 +
      ((1 - (1 - T.p z - T.q z)) * ((c - (1 + c) * t) / 2 * (1 - (c - (1 + c) * t) / 2)) +
        (1 - T.p z - T.q z) * (7 / 12)) ≤ T.pairs z := by
  have h1 := T.pairs_ge_left z
  have h2 := T.pairs_ge_right z
  have h3 := T.pairs_ge_fm z
  have h4 := T.fm_le
  have hp := T.p_nonneg z
  have hq := T.q_nonneg z
  have hpq := T.p_add_q z
  have e4 : ∑ z, T.c z * (T.p z + T.q z) = (1 + c) - (1 + c) * t := by
    rw [← ht, ← hz, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ ↦ by ring
  rw [e4, ha, hb] at h4
  rw [ha, hb] at h1 h2 h3
  generalize T.p z = p at *
  generalize T.q z = q at *
  generalize T.pairs z = m at *
  have key := case_b_label (a := a) (b := b) (c := c) (k := (c - (1 + c) * t) / 2)
    (r := 1 - p - q) (D := |(1 + a - p) - (1 + b - q)| / 2)
    (m := m - ((1 + a + b) ^ 2 / 4 - (1 + a + b) / 2)) hc hcb hba ha1 habc
    (by nlinarith) (by nlinarith) (by linarith) (by linarith) (by positivity)
    (by
      have : |(1 + a - p) - (1 + b - q)| ≤ 1 + a - b - (1 - p - q) :=
        abs_le.2 ⟨by linarith, by linarith⟩
      linarith)
    (by
      rcases abs_cases ((1 + a - p) - (1 + b - q)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith)
    (by
      have : (|(1 + a - p) - (1 + b - q)| / 2) ^ 2 = ((1 + a - p) - (1 + b - q)) ^ 2 / 4 := by
        rw [div_pow, sq_abs]; norm_num
      rw [this]
      nlinarith)
  linarith

/-- Inclusion and exclusion. -/
theorem mass_ge :
    (∑ x, T.a x) * (∑ y, T.b y) * (∑ z, T.c z) - (∑ z, T.c z) * T.fm -
      (∑ y, T.b y) * (∑ z, T.c z * T.p z) - (∑ x, T.a x) * (∑ z, T.c z * T.q z) +
      ∑ z, T.c z * (T.p z * T.q z) +
      ∑ y, T.b y * ((∑ x, T.a x * T.f x y) * (∑ z, T.c z * T.h y z)) ≤ T.mass := by
  have e0 : (∑ x, T.a x) * (∑ y, T.b y) * (∑ z, T.c z) =
      ∑ x, ∑ y, ∑ z, T.a x * T.b y * T.c z := by
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_mul]
    exact sum_congr rfl fun y _ ↦ mul_sum ..
  have e1 : (∑ z, T.c z) * T.fm = ∑ x, ∑ y, ∑ z, T.a x * T.b y * T.c z * T.f x y := by
    rw [fm, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_mul]
    exact sum_congr rfl fun z _ ↦ by ring
  have e2 : (∑ y, T.b y) * (∑ z, T.c z * T.p z) =
      ∑ x, ∑ y, ∑ z, T.a x * T.b y * T.c z * T.g x z := by
    have : ∑ z, T.c z * T.p z = ∑ x, ∑ z, T.a x * T.c z * T.g x z := by
      simp only [p, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ ↦ sum_congr rfl fun z _ ↦ by ring
    rw [this, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun z _ ↦ by ring
  have e3 : (∑ x, T.a x) * (∑ z, T.c z * T.q z) =
      ∑ x, ∑ y, ∑ z, T.a x * T.b y * T.c z * T.h y z := by
    have : ∑ z, T.c z * T.q z = ∑ y, ∑ z, T.b y * T.c z * T.h y z := by
      simp only [q, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ ↦ sum_congr rfl fun z _ ↦ by ring
    rw [this, sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun z _ ↦ by ring
  have e4 : ∑ z, T.c z * (T.p z * T.q z) =
      ∑ x, ∑ y, ∑ z, T.a x * T.b y * T.c z * (T.g x z * T.h y z) := by
    have this (x : α) : ∑ y, ∑ z, T.a x * T.b y * T.c z * (T.g x z * T.h y z) =
        ∑ z, ∑ y, T.a x * T.b y * T.c z * (T.g x z * T.h y z) := sum_comm
    rw [sum_congr rfl fun x _ ↦ this x, sum_comm]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [p, q, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ ↦ by ring
  have e5 : ∑ y, T.b y * ((∑ x, T.a x * T.f x y) * (∑ z, T.c z * T.h y z)) =
      ∑ x, ∑ y, ∑ z, T.a x * T.b y * T.c z * (T.f x y * T.h y z) := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun z _ ↦ by ring
  rw [e0, e1, e2, e3, e4, e5, mass]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦ ?_
  have h1 : 0 ≤ T.a x * T.b y * T.c z := mul_nonneg (mul_nonneg (T.a0 x) (T.b0 y)) (T.c0 z)
  have h2 : 0 ≤ T.f x y * T.g x z * (1 - T.h y z) :=
    mul_nonneg (mul_nonneg (T.f0 x y) (T.g0 x z)) (sub_nonneg.2 (T.h1 y z))
  nlinarith [mul_nonneg h1 h2]

theorem mass_ge_sorted (h1 : ∑ x, T.a x ≤ 2) (h2 : ∑ y, T.b y ≤ ∑ x, T.a x)
    (h3 : ∑ z, T.c z ≤ ∑ y, T.b y) :
    (∑ x, T.a x + ∑ y, T.b y + ∑ z, T.c z - 4) / 2 ≤ T.mass := by
  obtain ⟨a, ha⟩ : ∃ a, ∑ x, T.a x = 1 + a := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨b, hb⟩ : ∃ b, ∑ y, T.b y = 1 + b := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨c, hc⟩ : ∃ c, ∑ z, T.c z = 1 + c := ⟨_, (add_sub_cancel _ _).symm⟩
  have hz0 : 0 ≤ ∑ z, T.c z := sum_nonneg fun z _ ↦ T.c0 z
  rw [ha] at h1
  rw [ha, hb] at h2
  rw [hb, hc] at h3
  rw [hc] at hz0
  rw [ha, hb, hc, show 1 + a + (1 + b) + (1 + c) - 4 = a + b + c - 1 by ring]
  rcases le_or_gt (a + b + c - 1) 0 with hS | hS
  · linarith [T.mass_nonneg]
  rcases le_or_gt c 0 with hc0 | hc0
  · -- the smallest set has mass at most one
    have h (z) : (a + b - 1) / 2 ≤ T.pairs z := by
      have l := T.pairs_ge_left z
      have r := T.pairs_ge_right z
      rw [ha, hb] at l r
      exact case_a (by linarith) (by linarith) (by linarith) (T.p_nonneg z) (T.q_nonneg z)
        (T.p_add_q z) (by linarith) (by linarith)
    rw [mass_eq]
    have := sum_le_sum fun z (_ : z ∈ univ) ↦ mul_le_mul_of_nonneg_left (h z) (T.c0 z)
    rw [← sum_mul, hc] at this
    nlinarith
  rcases le_or_gt (2 * c ^ 2) ((a + b + c - 1) * (1 + c)) with hB | hC
  · obtain ⟨t, ht⟩ : ∃ t, ∑ z, T.c z * (1 - T.p z - T.q z) = (1 + c) * t :=
      ⟨(∑ z, T.c z * (1 - T.p z - T.q z)) / (1 + c), by field_simp⟩
    have ht0 : 0 ≤ t := by
      have : 0 ≤ (1 + c) * t := ht ▸ sum_nonneg fun z _ ↦
        mul_nonneg (T.c0 z) (by linarith [T.p_add_q z])
      exact nonneg_of_mul_nonneg_right this (by linarith)
    have ht1 : t ≤ 1 := by
      have : (1 + c) * t ≤ (1 + c) * 1 := by
        rw [← ht, mul_one, ← hc]
        exact sum_le_sum fun z _ ↦ mul_le_of_le_one_right (T.c0 z)
          (by linarith [T.p_nonneg z, T.q_nonneg z])
      exact le_of_mul_le_mul_left this (by linarith)
    have h := sum_le_sum fun z (_ : z ∈ univ) ↦ mul_le_mul_of_nonneg_left
      (T.label_b ha hb hc ht hc0 (by linarith) (by linarith) (by linarith) (by linarith)
        ht0 ht1 z) (T.c0 z)
    rw [mass_eq]
    refine (case_b_end hc0 hS.le hB ht0).trans (le_trans (le_of_eq ?_) h)
    generalize (c - (1 + c) * t) / 2 * (1 - (c - (1 + c) * t) / 2) = k
    generalize (1 + a + b) ^ 2 / 4 - (1 + a + b) / 2 = e
    have : ∑ z, T.c z * (e + ((1 - (1 - T.p z - T.q z)) * k + (1 - T.p z - T.q z) * (7 / 12))) =
        (∑ z, T.c z) * (e + k) + (∑ z, T.c z * (1 - T.p z - T.q z)) * (7 / 12 - k) := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun z _ ↦ by ring
    rw [this, hc, ht]
    ring
  · -- all pairs are small
    have hSc : a + b + c - 1 < c := by nlinarith
    have hb0 : 0 < b := by linarith
    have ha0 : 0 < a := by linarith
    have hbS : 0 ≤ b - (a + b + c - 1) := by linarith
    have g1 := T.mass_ge
    -- the last set
    have g2 : (1 + c) * (a * b) ≤ ∑ z, T.c z * (T.p z * T.q z) + T.mass +
        (∑ z, T.c z * (1 - T.p z - T.q z)) / 2 * (1 + a + b - c) := by
      have h (z) : a * b ≤ T.p z * T.q z + 1 * T.pairs z +
          (1 - T.p z - T.q z) / 2 * (1 + a + b - c) := by
        have l := T.pairs_ge_left z
        have r := T.pairs_ge_right z
        rw [ha, hb] at l r
        exact case_c_label hb0.le (by linarith) (by linarith) (T.p_nonneg z) (T.q_nonneg z)
          (by linarith [T.p_add_q z]) (by ring) zero_le_one (T.pairs_nonneg z)
          (by linarith) (by linarith) (by linarith) (by nlinarith) (by nlinarith) ha0.le
      have := sum_le_sum fun z (_ : z ∈ univ) ↦ mul_le_mul_of_nonneg_left (h z) (T.c0 z)
      rw [← sum_mul, hc] at this
      refine this.trans (le_of_eq ?_)
      rw [mass_eq, sum_div, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun z _ ↦ by ring
    -- the second set
    let U := T.swap'
    have ub : ∑ y, U.b y = 1 + c := hc
    have ua : ∑ y, U.a y = 1 + a := ha
    have uc : ∑ y, U.c y = 1 + b := hb
    have g3 : (1 + b) * (c * (1 - c)) ≤ ∑ y, T.b y * (U.p y * U.q y) +
        (1 + (b - (a + b + c - 1)) / a) * T.mass +
        (∑ y, T.b y * (1 - U.p y - U.q y)) / 2 * (1 + a + c - b) := by
      have h (y) : c * (1 - c) ≤ U.p y * U.q y +
          (1 + (b - (a + b + c - 1)) / a) * U.pairs y +
          (1 - U.p y - U.q y) / 2 * (1 + a + c - b) := by
        have l := U.pairs_ge_left y
        have r := U.pairs_ge_right y
        rw [ua, ub] at l r
        refine case_c_label hc0.le (by linarith) (by linarith) (U.p_nonneg y) (U.q_nonneg y)
          (by linarith [U.p_add_q y]) (by ring) (by positivity) (U.pairs_nonneg y)
          (by linarith) (by linarith) (le_of_eq ?_) (by nlinarith) le_rfl ha0.le
        field_simp
        ring
      have := sum_le_sum fun y (_ : y ∈ univ) ↦ mul_le_mul_of_nonneg_left (h y) (T.b0 y)
      rw [← sum_mul, hb] at this
      refine this.trans (le_of_eq ?_)
      rw [← T.mass_swap', mass_eq, sum_div, sum_mul, mul_sum, ← sum_add_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl fun y _ ↦ by simp only [U, swap']; ring
    have e6 : ∑ y, T.b y * ((∑ x, T.a x * T.f x y) * (∑ z, T.c z * T.h y z)) =
        ∑ y, T.b y * (U.p y * U.q y) := rfl
    rw [e6, ha, hb, hc] at g1
    -- the slacks
    have s1 : ∑ z, T.c z * (1 - T.p z - T.q z) =
        1 + c - ∑ z, T.c z * T.p z - ∑ z, T.c z * T.q z := by
      rw [← hc, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun z _ ↦ by ring
    have f1 : ∑ y, T.b y * U.p y = T.fm := by
      simp only [fm, p, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by simp only [U, swap']; ring
    have f2 : ∑ y, T.b y * U.q y = ∑ z, T.c z * T.q z := by
      simp only [q, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by simp only [U, swap']; ring
    have s2 : ∑ y, T.b y * (1 - U.p y - U.q y) = 1 + b - T.fm - ∑ z, T.c z * T.q z := by
      rw [← f1, ← f2, ← hb, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun z _ ↦ by ring
    have s3 : T.fm + ∑ z, T.c z * T.p z ≤ 1 + a := by
      have e : T.fm + ∑ z, T.c z * T.p z =
          ∑ x, T.a x * (∑ y, T.b y * T.f x y + ∑ z, T.c z * T.g x z) := by
        simp only [fm, p, mul_add, sum_add_distrib, mul_sum]
        congr 1
        · exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
        · rw [sum_comm]
          exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
      rw [e, ← ha]
      exact sum_le_sum fun x _ ↦ mul_le_of_le_one_right (T.a0 x) (T.da x)
    rw [s1] at g2
    rw [s2] at g3
    generalize ∑ z, T.c z * (T.p z * T.q z) = P at *
    generalize ∑ y, T.b y * (U.p y * U.q y) = P' at *
    generalize ∑ z, T.c z * T.p z = A at *
    generalize ∑ z, T.c z * T.q z = B at *
    generalize T.fm = C at *
    generalize T.mass = M at *
    have g4 : (3 + (b - (a + b + c - 1)) / a) * M ≥ (a + b + c - 1) * (1 - c - b * c) +
        (a + b + c - 1) ^ 2 / 2 + b * c * (3 * a + b) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + a - (C + A)) (by linarith : 0 ≤ 1 + b + c - a)]
    have g5 := case_c_end hc0 (by linarith) (by linarith) hS hC (by linarith)
    have g6 : (3 * a + (b - (a + b + c - 1))) * M =
        a * ((3 + (b - (a + b + c - 1)) / a) * M) := by field_simp
    have g7 := mul_le_mul_of_nonneg_left g4 ha0.le
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 3 * a + (b - (a + b + c - 1)))
    linarith

/-- **Three sets.** The triples without a conflict have mass at least `(x + y + z - 4) / 2`. -/
theorem le_mass (h1 : ∑ x, T.a x ≤ 2) (h2 : ∑ y, T.b y ≤ 2) (h3 : ∑ z, T.c z ≤ 2) :
    (∑ x, T.a x + ∑ y, T.b y + ∑ z, T.c z - 4) / 2 ≤ T.mass := by
  rcases le_total (∑ y, T.b y) (∑ x, T.a x) with h | h <;>
    rcases le_total (∑ z, T.c z) (∑ y, T.b y) with h' | h' <;>
    rcases le_total (∑ z, T.c z) (∑ x, T.a x) with h'' | h''
  · exact T.mass_ge_sorted h1 h h'
  · exact T.mass_ge_sorted h1 h h'
  · have := T.swap'.mass_ge_sorted h1 h'' h'
    rw [mass_swap'] at this
    simp only [swap'] at this
    linarith
  · have := T.swap'.swap.mass_ge_sorted h3 h'' h
    rw [mass_swap, mass_swap'] at this
    simp only [swap', swap] at this
    linarith
  · have := T.swap.mass_ge_sorted h2 h h''
    rw [mass_swap] at this
    simp only [swap] at this
    linarith
  · have := T.swap.swap'.mass_ge_sorted h2 h' h''
    rw [mass_swap', mass_swap] at this
    simp only [swap', swap] at this
    linarith
  · have := T.swap.mass_ge_sorted h2 h h''
    rw [mass_swap] at this
    simp only [swap] at this
    linarith
  · have := T.swap'.swap.swap'.mass_ge_sorted h3 h' h
    rw [mass_swap', mass_swap, mass_swap'] at this
    simp only [swap', swap] at this
    linarith

end Three

end MoreTransversals

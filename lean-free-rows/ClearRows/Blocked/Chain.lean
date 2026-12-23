module

public import ClearRows.Systems.Matching
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chains of rows

A chain is a sequence of rows in which only the two rows at the ends have pairs with the other rows:
the left end with one row `j`, and the right end with one row `k`. The value of the whole system
depends on the chain by four numbers only.

* `Chain.value_step`: one more row is added at the left end.
* `Good`: a chain that can be replaced by a single row.
-/

@[expose] public section

namespace ClearRows.Blocked

open Finset

/-- The numbers of a chain: the value `A` of the chain alone, and the values without the left end,
without the right end and without both, times the weights of these ends. -/
structure Chain where
  A : ℝ
  L : ℝ
  R : ℝ
  C : ℝ

namespace Chain

/-- The chain in the other direction. -/
def symm (c : Chain) : Chain := ⟨c.A, c.R, c.L, c.C⟩

/-- A row with weight `x` to the left and `y` to the right. -/
def row (d x y : ℝ) : Chain := ⟨2 - d, x, y, 0⟩

/-- One more row at the left end. It has the weight `a` on the chain and `y` on the next row. -/
def step (c : Chain) (d a y : ℝ) : Chain :=
  ⟨(2 - d) * c.A - a * c.L, y * c.A, (2 - d) * c.R - a * c.C, y * c.R⟩

variable {I : Type*} [DecidableEq I]

/-- The value of a chain and the rows `t`. The row `j` has weight `a` on the left end, and the row
`k` has weight `b` on the right end. -/
noncomputable def value (c : Chain) (d : I → ℝ) (l : I → I → ℝ) (t : Finset I) (j : I) (a : ℝ)
    (k : I) (b : ℝ) : ℝ :=
  c.A * val d l t - a * c.L * val d l (t.erase j) - b * c.R * val d l (t.erase k) +
    if j = k then 0 else a * b * c.C * val d l ((t.erase j).erase k)

variable {d : I → ℝ} {l : I → I → ℝ} {t : Finset I}

lemma value_symm (c : Chain) (d : I → ℝ) (l : I → I → ℝ) (t : Finset I) (j : I) (a : ℝ) (k : I)
    (b : ℝ) : c.symm.value d l t j a k b = c.value d l t k b j a := by
  by_cases h : j = k
  · subst h
    simp only [value, symm, ite_true]
    ring
  · simp only [value, symm, h, Ne.symm h, ite_false, erase_right_comm (a := j)]
    ring

/-- A sum with at most two terms. -/
lemma sum_eq_two {f g : I → ℝ} {j k : I} {a b : ℝ} (hjk : j ≠ k) (ha : j ∈ t ∨ a = 0)
    (hb : k ∈ t ∨ b = 0) (h : ∀ x ∈ t, f x = if x = j then a else if x = k then b else 0) :
    ∑ x ∈ t, f x * g x = a * g j + b * g k := by
  have e : ∑ x ∈ t, f x * g x =
      ∑ x ∈ t, ((if x = j then a * g j else 0) + if x = k then b * g k else 0) := by
    refine sum_congr rfl fun x hx ↦ ?_
    rw [h x hx]
    by_cases h1 : x = j
    · subst h1
      simp [hjk]
    · by_cases h2 : x = k
      · subst h2
        simp [h1]
      · simp [h1, h2]
  rw [e, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

lemma sum_eq_one {f g : I → ℝ} {j : I} {a : ℝ} (ha : j ∈ t ∨ a = 0)
    (h : ∀ x ∈ t, f x = if x = j then a else 0) : ∑ x ∈ t, f x * g x = a * g j := by
  rw [sum_congr rfl fun x hx ↦ by rw [h x hx, ite_mul, zero_mul]]
  rcases ha with ha | ha
  · rw [sum_eq_single j (fun x _ hx ↦ by simp [hx]) fun h ↦ absurd ha h]
    simp
  · simp [ha]

/-- A single row is a chain. -/
lemma value_row (hl : ∀ i j, l i j = l j i) {s : Finset I} {i j k : I} {x y a b : ℝ} (hi : i ∈ s)
    (hjk : j ≠ k) (ha : j ∈ s.erase i ∨ a = 0) (hb : k ∈ s.erase i ∨ b = 0)
    (h : ∀ m ∈ s.erase i, l i m = if m = j then x * a else if m = k then y * b else 0) :
    val d l s = (row (d i) x y).value d l (s.erase i) j a k b := by
  rw [val_eq hl hi, expand, sum_eq_two hjk (ha.imp_right fun h ↦ by rw [h, mul_zero])
    (hb.imp_right fun h ↦ by rw [h, mul_zero]) h]
  simp only [value, row, hjk, ite_false]
  ring

/-- **One more row at the left end.** -/
lemma value_step (hl : ∀ i j, l i j = l j i) (c : Chain) {j k m : I} {a b y g : ℝ} (hj : j ∈ t)
    (hjk : j ≠ k) (hm : m ∈ t.erase j ∨ g = 0)
    (h : ∀ x ∈ t.erase j, l j x = if x = m then y * g else 0) :
    c.value d l t j a k b = (c.step (d j) a y).value d l (t.erase j) m g k b := by
  have hm' : m ∈ t.erase j ∨ y * g = 0 := hm.imp_right fun h ↦ by rw [h, mul_zero]
  have hj' : j ∈ t.erase k := mem_erase.mpr ⟨hjk, hj⟩
  have e1 := val_eq (d := d) hl hj
  have e2 := val_eq (d := d) hl hj'
  rw [expand, sum_eq_one hm' h] at e1
  rw [expand, erase_right_comm] at e2
  have h' (x : I) (hx : x ∈ (t.erase j).erase k) : l j x = if x = m then y * g else 0 :=
    h x (mem_of_mem_erase hx)
  by_cases hmk : m = k
  · subst hmk
    rw [sum_eq_zero fun x hx ↦ by rw [h' x hx, ite_eq_right (ne_of_mem_erase hx), zero_mul],
      sub_zero] at e2
    simp only [value, step, hjk, ite_false, ite_true, e1, e2]
    ring
  · rw [sum_eq_one (hm'.imp_left fun h ↦ mem_erase.mpr ⟨hmk, h⟩) h'] at e2
    simp only [value, step, hjk, hmk, ite_false, e1, e2, erase_right_comm (a := k) (b := m)]
    ring

/-- The two ends of the chain are closed by one row. -/
lemma value_close (hl : ∀ i j, l i j = l j i) (c : Chain) {j : I} {a b : ℝ} (hj : j ∈ t)
    (h : ∀ x ∈ t.erase j, l j x = 0) : c.value d l t j a j b =
      ((c.step (d j) a b).A - (c.step (d j) a b).C) * val d l (t.erase j) := by
  have e := val_eq (d := d) hl hj
  rw [expand, sum_eq_zero fun x hx ↦ by rw [h x hx, zero_mul], sub_zero] at e
  simp only [value, step, ite_true, e]
  ring

/-- The conditions for all chains that occur, where `σ` is the sum of the numbers `d`. -/
structure Fit (c : Chain) (σ : ℝ) : Prop where
  C_nonneg : 0 ≤ c.C
  L_ge : c.C ≤ c.L
  R_ge : c.C ≤ c.R
  E_nonneg : 0 ≤ c.A - c.L - c.R + c.C
  left : 1 - σ ≤ c.A - c.L
  right : 1 - σ ≤ c.A - c.R
  both : 2 - σ ≤ 2 * c.A - c.L - c.R

/-- The conditions for a chain that can be replaced by a single row. -/
structure Good (c : Chain) (σ : ℝ) : Prop extends Fit c σ where
  main : 2 - σ ≤ c.A - c.C

/-- The weights of a row at a corner, if it has no heavy pair. -/
def Corner (d x y : ℝ) : Prop :=
  x = min (2 - d) 1 ∧ y = max (1 - d) 0 ∨ x = max (1 - d) 0 ∧ y = min (2 - d) 1

lemma Corner.cases {d x y : ℝ} (h : Corner d x y) :
    d ≤ 1 ∧ (x = 1 ∧ y = 1 - d ∨ x = 1 - d ∧ y = 1) ∨
      1 ≤ d ∧ (x = 2 - d ∧ y = 0 ∨ x = 0 ∧ y = 2 - d) := by
  rcases le_total d 1 with hd | hd
  · rw [Corner, min_eq_right (by linarith), max_eq_left (by linarith)] at h
    exact .inl ⟨hd, h⟩
  · rw [Corner, min_eq_left (by linarith), max_eq_right (by linarith)] at h
    exact .inr ⟨hd, h⟩

lemma fit_row {d x y : ℝ} (d0 : 0 ≤ d) (d2 : d ≤ 2) (h : Corner d x y) : (row d x y).Fit d := by
  rcases h.cases with ⟨hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    constructor <;> simp only [row] <;> linarith

/-- **A row without heavy pair gives a good chain.** -/
lemma Fit.step {c : Chain} {σ d x y : ℝ} (h : c.Fit σ) (d0 : 0 ≤ d) (σ0 : 0 ≤ σ) (hs : σ + d ≤ 2)
    (hc : Corner d x y) : (c.step d x y).Good (σ + d) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have p0 : 0 ≤ c.A - c.L := by linarith
  have q0 : 0 ≤ c.A - c.R := by linarith
  rcases hc.cases with ⟨hd, hc⟩ | ⟨hd, hc⟩
  · have e : 0 ≤ 1 - d := sub_nonneg.mpr hd
    -- Both sums of the two differences, with the weights `1` and `1 - d`.
    have k1 : 2 - σ - d ≤ (c.A - c.L) + (1 - d) * (c.A - c.R) := by
      rcases le_total σ 1 with hσ | hσ
      · nlinarith [mul_nonneg e (sub_nonneg.mpr h7), mul_nonneg d0 (sub_nonneg.mpr h5)]
      · nlinarith [mul_nonneg e (sub_nonneg.mpr h7), mul_nonneg d0 p0,
          mul_nonneg d0 (sub_nonneg.mpr hσ)]
    have k2 : 2 - σ - d ≤ (1 - d) * (c.A - c.L) + (c.A - c.R) := by
      rcases le_total σ 1 with hσ | hσ
      · nlinarith [mul_nonneg e (sub_nonneg.mpr h7), mul_nonneg d0 (sub_nonneg.mpr h6)]
      · nlinarith [mul_nonneg e (sub_nonneg.mpr h7), mul_nonneg d0 q0,
          mul_nonneg d0 (sub_nonneg.mpr hσ)]
    have k3 := mul_nonneg e h1
    have k4 := mul_nonneg e h4
    have k5 := mul_nonneg e (sub_nonneg.mpr h2)
    have k6 := mul_nonneg e (sub_nonneg.mpr h3)
    have k7 := mul_nonneg e p0
    have k8 := mul_nonneg e q0
    have k9 := mul_nonneg d0 σ0
    have k10 := mul_nonneg e (sub_nonneg.mpr h5)
    have k11 := mul_nonneg e (sub_nonneg.mpr h6)
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp only [Chain.step] <;> nlinarith
  · have e : 0 ≤ 2 - d := by linarith
    have k1 : 2 - σ - d ≤ (2 - d) * (c.A - c.L) := by
      nlinarith [mul_nonneg e (sub_nonneg.mpr h5), mul_nonneg σ0 (sub_nonneg.mpr hd)]
    have k2 : 2 - σ - d ≤ (2 - d) * (c.A - c.R) := by
      nlinarith [mul_nonneg e (sub_nonneg.mpr h6), mul_nonneg σ0 (sub_nonneg.mpr hd)]
    have k3 := mul_nonneg e h1
    have k4 := mul_nonneg e h4
    have k5 := mul_nonneg e (sub_nonneg.mpr h2)
    have k6 := mul_nonneg e (sub_nonneg.mpr h3)
    have k7 := mul_nonneg e p0
    have k8 := mul_nonneg e q0
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp only [Chain.step] <;> nlinarith

/-- The chain of a heavy pair. The rows have the weight `1 + h` on each other. -/
def pair (d d' h : ℝ) : Chain := (row d 1 (1 - h - d)).step d' (1 + h) (1 - h - d')

lemma pair_symm (d d' h : ℝ) : (pair d d' h).symm = pair d' d h := by
  simp only [pair, step, row, Chain.symm, mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma fit_pair {d d' h : ℝ} (d0 : 0 ≤ d) (d0' : 0 ≤ d') (h0 : 0 ≤ h) (h1 : h + d ≤ 1)
    (h1' : h + d' ≤ 1) : (pair d d' h).Fit (d + d') := by
  have e : 0 ≤ 1 - h - d := by linarith
  have e' : 0 ≤ 1 - h - d' := by linarith
  constructor <;> simp only [pair, step, row] <;>
    nlinarith [mul_nonneg e e', mul_nonneg h0 e, mul_nonneg h0 e', mul_nonneg h0 h0,
      mul_nonneg d0 d0', mul_nonneg h0 d0, mul_nonneg h0 d0']

/-- A concave quadratic function is large if it is large at the ends of the interval. -/
lemma le_of_concave {S r₀ r₁ r₂ x X : ℝ} (x0 : 0 ≤ x) (hx : x ≤ X) (h2 : r₂ ≤ 0) (h0 : S ≤ r₀)
    (h1 : S ≤ r₀ + r₁ * X + r₂ * X ^ 2) : S ≤ r₀ + r₁ * x + r₂ * x ^ 2 := by
  rcases (x0.trans hx).eq_or_lt with h | h
  · have : x = 0 := le_antisymm (h ▸ hx) x0
    simpa [this] using h0
  · refine sub_nonneg.mp (nonneg_of_mul_nonneg_right (a := X) ?_ h)
    have e : X * (r₀ + r₁ * x + r₂ * x ^ 2 - S) = (X - x) * (r₀ - S) +
        x * (r₀ + r₁ * X + r₂ * X ^ 2 - S) + -r₂ * (x * X * (X - x)) := by ring
    rw [e]
    have hx' := sub_nonneg.mpr hx
    exact add_nonneg (add_nonneg (mul_nonneg hx' (sub_nonneg.mpr h0))
      (mul_nonneg x0 (sub_nonneg.mpr h1)))
        (mul_nonneg (neg_nonneg.mpr h2) (mul_nonneg (mul_nonneg x0 h.le) hx'))

/-- A lower bound for the value of two rows, where `s` is the sum of the numbers `d`. -/
noncomputable def weak (s : ℝ) : ℝ := (2 - s) * (4 - s) / 4

lemma weak_nonneg {s : ℝ} (hs : s ≤ 2) : 0 ≤ weak s :=
  div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)

lemma weak_le {s : ℝ} (s0 : 0 ≤ s) (hs : s ≤ 2) : weak s ≤ 2 - s := by
  unfold weak
  nlinarith

lemma weak_add_le {a b : ℝ} (b0 : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 2) :
    weak (a + b) ≤ (2 - a) * (1 - b) := by
  unfold weak
  nlinarith [mul_nonneg (sub_nonneg.mpr hba) (by linarith : 0 ≤ 2 - (a - b))]

/-- The product of the bounds for two parts without pairs between them. -/
lemma le_weak_mul {σ τ : ℝ} (σ0 : 0 ≤ σ) (τ0 : 0 ≤ τ) (hs : σ + τ ≤ 2) :
    2 - σ - τ ≤ weak σ * weak τ := by
  have h0 := mul_nonneg σ0 τ0
  have h1 : 4 - 2 * (σ + τ) ≤ (2 - σ) * (2 - τ) := by linarith
  have h2 : 16 - 4 * (σ + τ) ≤ (4 - σ) * (4 - τ) := by linarith
  have h3 := mul_le_mul h1 h2 (by linarith) (by nlinarith)
  unfold weak
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - (σ + τ)) (by linarith : 0 ≤ 2 - (σ + τ))]

/-- The estimate for two heavy pairs if the second one has the largest possible weight. -/
lemma pair_pair_aux {a b c d h : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (d0 : 0 ≤ d)
    (h0 : 0 ≤ h) (ha : h + a ≤ 1) (hb : h + b ≤ 1) (hc : c ≤ 1) (hdc : d ≤ c)
    (hs : a + b + c + d ≤ 2) : 2 - (a + b + c + d) ≤
      (1 + h) * ((2 - c) * ((1 - b) * (1 - d) + (1 - h - a) * (1 - c))) := by
  have e : (1 + h) * ((2 - c) * ((1 - b) * (1 - d) + (1 - h - a) * (1 - c))) =
      (2 - c) * ((1 - b) * (1 - d) + (1 - a) * (1 - c)) +
        (2 - c) * ((1 - b) * (1 - d) - a * (1 - c)) * h + -((2 - c) * (1 - c)) * h ^ 2 := by ring
  have a1 : 0 ≤ 1 - a := by linarith
  have b1 : 0 ≤ 1 - b := by linarith
  have c1 : 0 ≤ 1 - c := by linarith
  have d1 : 0 ≤ 1 - d := by linarith
  have bd := mul_nonneg b0 d0
  have ac := mul_nonneg a0 c0
  rw [e]
  have start : 2 - (a + b + c + d) ≤ (2 - c) * ((1 - b) * (1 - d) + (1 - a) * (1 - c)) := by
    nlinarith [mul_nonneg c1 (add_nonneg (mul_nonneg b1 d1) (mul_nonneg a1 c1))]
  have neg : -((2 - c) * (1 - c)) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (by linarith) c1)
  rcases le_total b a with hba | hba
  · refine le_of_concave h0 (by linarith : h ≤ 1 - a) neg start ?_
    have h4 := mul_le_mul (weak_add_le b0 hba (by linarith)) (weak_add_le d0 hdc (by linarith))
      (weak_nonneg (by linarith)) (mul_nonneg (by linarith) b1)
    have h5 := le_weak_mul (add_nonneg a0 b0) (add_nonneg c0 d0) (by linarith)
    refine (by linarith : _ ≤ (2 - a) * (1 - b) * ((2 - c) * (1 - d))).trans_eq ?_
    ring
  · refine le_of_concave h0 (by linarith : h ≤ 1 - b) neg start ?_
    -- The difference is linear in `a` and in `d`, so the ends of the intervals are enough.
    have key : 2 - b - c ≤ ((2 - b) * (2 - c) * (1 - b * c) +
        (1 - (2 - b) * (2 - c) * (1 - b)) * d + 0 * d ^ 2) +
          (1 - (2 - b) * (2 - c) * (1 - c)) * a + 0 * a ^ 2 := by
      have bc := mul_nonneg b1 c1
      refine le_of_concave a0 hba le_rfl ?_ ?_
      · refine le_of_concave d0 hdc le_rfl ?_ ?_
        · have h1 : b * c ≤ ((b + c) / 2) ^ 2 := by nlinarith [sq_nonneg (b - c)]
          have r0 : 0 ≤ 1 - (b + c) / 2 := by linarith
          have h2 : 0 ≤ 2 * (1 - (b + c) / 2) + (1 - 4 * (1 - (b + c) / 2)) * (b * c) +
              -1 * (b * c) ^ 2 := by
            refine le_of_concave (mul_nonneg b0 c0) h1 (by norm_num) (by linarith) ?_
            have r1 : 0 ≤ (b + c) / 2 := by linarith
            generalize (b + c) / 2 = r at r0 r1
            have h3 : 0 ≤ (1 - r) * (1 - r) * (2 + 2 * r - r ^ 2) :=
              mul_nonneg (mul_nonneg r0 r0) (by nlinarith)
            linarith
          linarith
        · nlinarith [mul_nonneg c1 (mul_nonneg b1 (by linarith : 0 ≤ 2 - b)), mul_nonneg b0 c0,
            mul_nonneg c1 (by linarith : 0 ≤ 2 - b)]
      · have h1 : 2 - 2 * b - 2 * c ≤ (2 - b) * (2 - c) * ((1 - b) * (1 - c)) := by
          rcases le_total (b + c) 1 with h | h
          · have h2 := mul_nonneg b0 c0
            have h3 := mul_le_mul (by linarith : 2 ≤ (2 - b) * (2 - c))
              (by linarith : 1 - b - c ≤ (1 - b) * (1 - c)) (by linarith) (by nlinarith)
            linarith
          · exact le_trans (by linarith)
              (mul_nonneg (mul_nonneg (by linarith) (by linarith)) bc)
        have h2 : 2 - 2 * b - c ≤ (2 - b) * (2 - c) * (1 - b) := by
          nlinarith [mul_nonneg b1 (mul_nonneg b1 (by linarith : 0 ≤ 2 - c)), mul_nonneg b0 c0]
        have e : (2 - b) * (2 - c) * (1 - b * c) + (1 - (2 - b) * (2 - c) * (1 - b)) * d +
            0 * d ^ 2 + (1 - (2 - b) * (2 - c) * (1 - c)) * b + 0 * b ^ 2 =
              ((2 - b) * (2 - c) * (1 - b) + b) +
                (1 - (2 - b) * (2 - c) * (1 - b)) * d + 0 * d ^ 2 := by ring
        rw [e]
        refine le_of_concave d0 hdc le_rfl (by linarith) ?_
        linarith
    linarith

/-- **Two heavy pairs give a good chain.** -/
lemma good_pair_pair {a b h c d k : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (d0 : 0 ≤ d)
    (h0 : 0 ≤ h) (k0 : 0 ≤ k) (ha : h + a ≤ 1) (hb : h + b ≤ 1) (hc : k + c ≤ 1) (hd : k + d ≤ 1)
    (hs : a + b + c + d ≤ 2) :
    (((pair a b h).step c (1 - k - c) 1).step d (1 + k) (1 - k - d)).Good (a + b + c + d) := by
  have main : 2 - (a + b + c + d) ≤ (1 + h) * (h * ((2 - c) * (2 - d) - (1 + k)) +
      (1 + k) * ((1 - h - b) * (1 - d) + (1 - h - a) * (1 - c))) := by
    have e : (1 + h) * (h * ((2 - c) * (2 - d) - (1 + k)) +
        (1 + k) * ((1 - h - b) * (1 - d) + (1 - h - a) * (1 - c))) =
          (1 + h) * (h * ((2 - c) * (2 - d) - 1) + (1 - h - b) * (1 - d) + (1 - h - a) * (1 - c)) +
            (1 + h) * ((1 - h - b) * (1 - d) + (1 - h - a) * (1 - c) - h) * k + 0 * k ^ 2 := by ring
    have start : 2 - (a + b + c + d) ≤ (1 + h) *
        (h * ((2 - c) * (2 - d) - 1) + (1 - h - b) * (1 - d) + (1 - h - a) * (1 - c)) := by
      have h1 : 2 - (a + b + c + d) ≤
          h * ((2 - c) * (2 - d) - 1) + (1 - h - b) * (1 - d) + (1 - h - a) * (1 - c) := by
        nlinarith [mul_nonneg h0 (mul_nonneg (by linarith : 0 ≤ 1 - c) (by linarith : 0 ≤ 1 - d)),
          mul_nonneg b0 d0, mul_nonneg a0 c0]
      nlinarith
    rw [e]
    rcases le_total d c with hdc | hdc
    · refine le_of_concave k0 (by linarith : k ≤ 1 - c) le_rfl start ?_
      refine (pair_pair_aux a0 b0 c0 d0 h0 ha hb (by linarith) hdc hs).trans_eq ?_
      ring
    · refine le_of_concave k0 (by linarith : k ≤ 1 - d) le_rfl start ?_
      have h1 := pair_pair_aux b0 a0 d0 c0 h0 hb ha (by linarith) hdc (by linarith)
      refine le_trans (by linarith) (h1.trans_eq ?_)
      ring
  have prod {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (hxy : x + y ≤ a + b + c + d) :
      1 - (a + b + c + d) ≤ (1 - x) * (1 - y) := by nlinarith [mul_nonneg x0 y0]
  have left := prod a0 c0 (by linarith)
  have right := prod b0 d0 (by linarith)
  have hk : 1 ≤ (1 + h) * (1 + k) := by nlinarith [mul_nonneg h0 k0]
  have left' : (1 - a) * (1 - c) ≤ (1 + h) * (1 + k) * ((1 - a) * (1 - c)) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) hk
  have right' : (1 - b) * (1 - d) ≤ (1 + h) * (1 + k) * ((1 - b) * (1 - d)) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) hk
  -- The weights that are left for the other rows.
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - h - a := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - h - b := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = 1 - k - c := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - k - d := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  have v0 : 0 ≤ v := by linarith
  have p0 : 0 ≤ p := by linarith
  have q0 : 0 ≤ q := by linarith
  obtain rfl : a = 1 - h - u := by linarith
  obtain rfl : b = 1 - h - v := by linarith
  obtain rfl : c = 1 - k - p := by linarith
  obtain rfl : d = 1 - k - q := by linarith
  clear hu hv hp hq prod
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp only [pair, Chain.step, row]
  · have : 0 ≤ u * q * ((1 + h) * (1 + k) + p * (1 + h) + v * (1 + k)) := by positivity
    linarith
  · have : 0 ≤ q * (1 + h) * (h * (1 + k) + p * h + v * (1 + k)) := by positivity
    linarith
  · have : 0 ≤ u * (1 + k) * (k * (1 + h) + p * (1 + h) + v * k) := by positivity
    linarith
  · have : 0 ≤ (1 + h) * (1 + k) * (h * k + p * h + v * k) := by positivity
    linarith
  · have : 0 ≤ v * k * (1 + k) * (1 + h + u) := by positivity
    linarith
  · have : 0 ≤ p * h * (1 + h) * (1 + k + q) := by positivity
    linarith
  · have h1 : 0 ≤ v * k * (1 + k) * (1 + h + u) := by positivity
    have h2 : 0 ≤ p * h * (1 + h) * (1 + k + q) := by positivity
    have h3 : 2 - (1 - h - u + (1 - h - v) + (1 - k - p) + (1 - k - q)) ≤
        (1 - (1 - h - u)) * (1 - (1 - k - p)) + (1 - (1 - h - v)) * (1 - (1 - k - q)) := by
      linarith [mul_nonneg a0 c0, mul_nonneg b0 d0]
    linarith
  · have : 0 ≤ u * v * k * (1 + k) := by positivity
    linarith

end Chain

end ClearRows.Blocked

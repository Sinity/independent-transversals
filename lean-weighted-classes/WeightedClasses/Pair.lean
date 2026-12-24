module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic

/-!
# Two rows and one component

`exists_density`: two rows with probability laws `p` and `q` have a joint law with these marginals,
supported on the pairs that are allowed, whose density `h` with respect to the product law satisfies
`∑ p q h ^ 2 ≤ 2`. Allowed are the pairs without a conflict in which at least one of the two labels
belongs to a given component; the sides `A` and `B` of the component have total probability more
than `1`.
-/

@[expose] public noncomputable section
open Finset
open scoped Classical
namespace WeightedClasses

/-- An affine map of a compact convex set into itself has a fixed point: the averages of an orbit
are moved less and less. -/
theorem exists_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsCompact K) (conv : Convex ℝ K) {x₀ : E} (h₀ : x₀ ∈ K) {T : E → E}
    (hT : Set.MapsTo T K K) (cont : Continuous T)
    (aff : ∀ x y : E, ∀ s t : ℝ, s + t = 1 → T (s • x + t • y) = s • T x + t • T y) :
    ∃ x ∈ K, T x = x := by
  have orbit : ∀ n : ℕ, T^[n] x₀ ∈ K := fun n => hT.iterate n h₀
  have avg : ∀ n : ℕ, ∃ c ∈ K, T c - c = (1 / ((n : ℝ) + 1)) • (T^[n + 1] x₀ - x₀) := by
    intro n
    induction n with
    | zero => exact ⟨x₀, h₀, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc, e⟩ := ih
      have n1 : (0 : ℝ) < n + 1 := by positivity
      have n2 : (0 : ℝ) < n + 1 + 1 := by positivity
      have hst : ((n : ℝ) + 1) / (n + 1 + 1) + 1 / (n + 1 + 1) = 1 := by field_simp
      refine ⟨(((n : ℝ) + 1) / (n + 1 + 1)) • c + (1 / ((n : ℝ) + 1 + 1)) • T^[n + 1] x₀,
        conv hc (orbit _) (by positivity) (by positivity) hst, ?_⟩
      have e' : T c = c + (1 / ((n : ℝ) + 1)) • (T^[n + 1] x₀ - x₀) := by rw [← e]; abel
      have m : ((n : ℝ) + 1) / (n + 1 + 1) * (1 / (n + 1)) = 1 / (n + 1 + 1) := by field_simp
      rw [aff _ _ _ _ hst, e', smul_add, smul_smul, m, ← Function.iterate_succ_apply' T (n + 1)]
      push_cast
      simp only [smul_sub]
      abel
  obtain ⟨c, hc, hmin⟩ := hK.exists_isMinOn ⟨x₀, h₀⟩ (cont.sub continuous_id).norm.continuousOn
  refine ⟨c, hc, ?_⟩
  obtain ⟨D, hD⟩ := hK.isBounded.exists_norm_le
  have bound : ∀ n : ℕ, ‖T c - c‖ ≤ (2 * D) * (1 / ((n : ℝ) + 1)) := by
    intro n
    obtain ⟨d, hd, e⟩ := avg n
    have h1 : ‖T c - c‖ ≤ ‖T d - d‖ := hmin hd
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    have h2 := (norm_sub_le (T^[n + 1] x₀) x₀).trans (add_le_add (hD _ (orbit _)) (hD _ h₀))
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * D)
  rw [mul_zero] at lim
  have h0 := ge_of_tendsto' lim bound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The indicator of a relation. -/
def rel (R : X → Y → Prop) (x : X) (y : Y) : ℝ := if R x y then 1 else 0

omit [Fintype X] [Fintype Y] in
theorem rel_nonneg (R : X → Y → Prop) (x : X) (y : Y) : 0 ≤ rel R x y := by
  unfold rel; split_ifs <;> norm_num

omit [Fintype X] [Fintype Y] in
theorem rel_le_one (R : X → Y → Prop) (x : X) (y : Y) : rel R x y ≤ 1 := by
  unfold rel; split_ifs <;> norm_num

/-- What row `x` still needs, divided by its allowed mass. -/
def need (q : Y → ℝ) (R : X → Y → Prop) (b : Y → ℝ) (x : X) : ℝ :=
  (1 - ∑ y, q y * rel R x y * b y) / ∑ y, q y * rel R x y

/-- `need` with a constant added, so that its mean is `1`. -/
def next (p : X → ℝ) (q : Y → ℝ) (R : X → Y → Prop) (b : Y → ℝ) (x : X) : ℝ :=
  need q R b x + (1 - ∑ x, p x * need q R b x)

section Next

variable {p : X → ℝ} {q : Y → ℝ} {R : X → Y → Prop}

omit [Fintype X] in
theorem need_affine (b b' : Y → ℝ) {s t : ℝ} (h : s + t = 1) (x : X) :
    need q R (s • b + t • b') x = s * need q R b x + t * need q R b' x := by
  have e : ∑ y, q y * rel R x y * (s • b + t • b') y =
      s * ∑ y, q y * rel R x y * b y + t * ∑ y, q y * rel R x y * b' y := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [need]
  rw [e, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  linear_combination -h

theorem next_affine (b b' : Y → ℝ) {s t : ℝ} (h : s + t = 1) :
    next p q R (s • b + t • b') = s • next p q R b + t • next p q R b' := by
  funext x
  have e : ∑ x, p x * need q R (s • b + t • b') x =
      s * ∑ x, p x * need q R b x + t * ∑ x, p x * need q R b' x := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [need_affine b b' h]; ring
  simp only [next, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [e, need_affine b b' h]
  linear_combination -h

theorem next_continuous : Continuous (next p q R) := by
  unfold next need
  fun_prop

variable (hp : ∀ x, 0 ≤ p x) (p1 : ∑ x, p x = 1) (hq : ∀ y, 0 ≤ q y)
  (hr : ∀ x, 1 / 2 ≤ ∑ y, q y * rel R x y) (hc : ∀ y, 1 / 2 ≤ ∑ x, p x * rel R x y)
  {b : Y → ℝ} (hb : ∀ y, 0 ≤ b y) (b1 : ∑ y, q y * b y = 1)

include hq hr hb b1 in
omit [Fintype X] in
theorem need_nonneg (x : X) : 0 ≤ need q R b x := by
  refine div_nonneg (sub_nonneg.mpr ?_) (by linarith [hr x])
  rw [← b1]
  refine sum_le_sum fun y _ => ?_
  have := mul_le_mul_of_nonneg_left (rel_le_one R x y) (mul_nonneg (hq y) (hb y))
  linarith

include hq hr hb b1 in
omit [Fintype X] in
theorem need_le (x : X) : need q R b x ≤ 2 * (1 - ∑ y, q y * rel R x y * b y) := by
  have h0 := need_nonneg hq hr hb b1 x
  have s0 : 0 < ∑ y, q y * rel R x y := by linarith [hr x]
  have e : need q R b x * ∑ y, q y * rel R x y = 1 - ∑ y, q y * rel R x y * b y :=
    div_mul_cancel₀ _ s0.ne'
  have := mul_le_mul_of_nonneg_left (hr x) h0
  linarith

include hp p1 hq hr hc hb b1 in
theorem mean_need_le : ∑ x, p x * need q R b x ≤ 1 := by
  have h1 : ∑ x, p x * need q R b x ≤ ∑ x, p x * (2 * (1 - ∑ y, q y * rel R x y * b y)) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (need_le hq hr hb b1 x) (hp x)
  have h2 : ∑ x, p x * (2 * (1 - ∑ y, q y * rel R x y * b y)) =
      2 - 2 * ∑ y, q y * b y * ∑ x, p x * rel R x y := by
    have e : ∑ y, q y * b y * ∑ x, p x * rel R x y =
        ∑ x, p x * ∑ y, q y * rel R x y * b y := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [e, mul_sum]
    calc _ = ∑ x, (2 * p x - 2 * (p x * ∑ y, q y * rel R x y * b y)) :=
          sum_congr rfl fun x _ => by ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, p1, mul_one]
  have h3 : ∑ y, q y * b y * (1 / 2) ≤ ∑ y, q y * b y * ∑ x, p x * rel R x y :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hc y) (mul_nonneg (hq y) (hb y))
  rw [← sum_mul, b1] at h3
  linarith

include hp p1 hq hr hc hb b1 in
theorem next_mem : (∀ x, 0 ≤ next p q R b x) ∧ (∀ x, next p q R b x ≤ 3) ∧
    ∑ x, p x * next p q R b x = 1 := by
  have m := mean_need_le hp p1 hq hr hc hb b1
  have m0 : 0 ≤ ∑ x, p x * need q R b x :=
    sum_nonneg fun x _ => mul_nonneg (hp x) (need_nonneg hq hr hb b1 x)
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · have := need_nonneg hq hr hb b1 x
    unfold next
    linarith
  · have h1 := need_le hq hr hb b1 x
    have h2 : 0 ≤ ∑ y, q y * rel R x y * b y :=
      sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hq y) (rel_nonneg R x y)) (hb y)
    unfold next
    linarith
  · simp only [next, mul_add, sum_add_distrib]
    rw [← sum_mul, p1]
    ring

end Next

/-- **Additive densities.** If every label is allowed with at least half of the other row, there is a
density as required. -/
theorem exists_additive {p : X → ℝ} {q : Y → ℝ} {R : X → Y → Prop} (hp : ∀ x, 0 ≤ p x)
    (p1 : ∑ x, p x = 1) (hq : ∀ y, 0 ≤ q y) (q1 : ∑ y, q y = 1)
    (hr : ∀ x, 1 / 2 ≤ ∑ y, q y * rel R x y) (hc : ∀ y, 1 / 2 ≤ ∑ x, p x * rel R x y) :
    ∃ h : X → Y → ℝ, (∀ x y, 0 ≤ h x y) ∧ (∀ x y, h x y ≠ 0 → R x y) ∧
      (∀ x, ∑ y, q y * h x y = 1) ∧ (∀ y, ∑ x, p x * h x y = 1) ∧
      ∑ x, ∑ y, p x * q y * h x y ^ 2 ≤ 2 := by
  let R' : Y → X → Prop := fun y x => R x y
  have hr' : ∀ y, 1 / 2 ≤ ∑ x, p x * rel R' y x := hc
  have hc' : ∀ x, 1 / 2 ≤ ∑ y, q y * rel R' y x := hr
  let K : Set (Y → ℝ) := Set.Icc 0 3 ∩ {b | ∑ y, q y * b y = 1}
  have cK : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have vK : Convex ℝ K := by
    refine (convex_Icc _ _).inter fun b hb b' hb' s t _ _ hst => ?_
    change ∑ y, q y * b y = 1 at hb
    change ∑ y, q y * b' y = 1 at hb'
    change ∑ y, q y * (s • b + t • b') y = 1
    calc _ = s * ∑ y, q y * b y + t * ∑ y, q y * b' y := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun y _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      _ = 1 := by rw [hb, hb', mul_one, mul_one, hst]
  have hK : (1 : Y → ℝ) ∈ K :=
    ⟨⟨fun _ => zero_le_one, fun _ => by norm_num⟩, by simpa using q1⟩
  obtain ⟨b, ⟨⟨hb, _⟩, b1⟩, fix⟩ := exists_fixed cK vK hK
    (T := fun b => next q p R' (next p q R b))
    (fun b hb => by
      obtain ⟨h1, _, h3⟩ := next_mem hp p1 hq hr hc hb.1.1 hb.2
      obtain ⟨h4, h5, h6⟩ := next_mem hq q1 hp hr' hc' h1 h3
      exact ⟨⟨h4, h5⟩, h6⟩)
    (next_continuous.comp next_continuous)
    fun x y s t hst => by simp only [next_affine _ _ hst]
  replace b1 : ∑ y, q y * b y = 1 := b1
  replace hb : ∀ y, 0 ≤ b y := hb
  set a := next p q R b with ha
  obtain ⟨a0, _, a1⟩ := next_mem hp p1 hq hr hc hb b1
  rw [← ha] at a0 a1
  set c := 1 - ∑ x, p x * need q R b x with hcdef
  set e := 1 - ∑ y, q y * need p R' a y with hedef
  have c0 : 0 ≤ c := sub_nonneg.mpr (mean_need_le hp p1 hq hr hc hb b1)
  have eq1 : ∀ x, ∑ y, q y * rel R x y * (a x + b y - c) = 1 := by
    intro x
    have s0 : 0 < ∑ y, q y * rel R x y := by linarith [hr x]
    have h1 : a x - c = need q R b x := by rw [ha, next]; ring
    calc _ = (a x - c) * ∑ y, q y * rel R x y + ∑ y, q y * rel R x y * b y := by
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun y _ => by ring
      _ = 1 := by rw [h1, need, div_mul_cancel₀ _ s0.ne']; ring
  have eq2 : ∀ y, ∑ x, p x * rel R x y * (a x + b y - e) = 1 := by
    intro y
    have s0 : 0 < ∑ x, p x * rel R' y x := by linarith [hr' y]
    have h1 : b y - e = need p R' a y := by
      have := congrFun fix y
      change next q p R' a y = b y at this
      rw [← this, next]; ring
    calc _ = (b y - e) * ∑ x, p x * rel R' y x + ∑ x, p x * rel R' y x * a x := by
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun x _ => by simp only [rel, R']; ring
      _ = 1 := by rw [h1, need, div_mul_cancel₀ _ s0.ne']; ring
  -- both constants are the same
  set M := ∑ x, p x * ∑ y, q y * rel R x y with hM
  have M0 : 0 < M := by
    have := sum_le_sum fun x (_ : x ∈ univ) => mul_le_mul_of_nonneg_left (hr x) (hp x)
    rw [← sum_mul, p1] at this
    linarith
  have hce : c = e := by
    have t1 : ∑ x, p x * ∑ y, q y * rel R x y * (a x + b y - c) = 1 := by simp [eq1, p1]
    have t2 : ∑ y, q y * ∑ x, p x * rel R x y * (a x + b y - e) = 1 := by simp [eq2, q1]
    have t3 : ∑ y, q y * ∑ x, p x * rel R x y * (a x + b y - e) =
        ∑ x, p x * ∑ y, q y * rel R x y * (a x + b y - c) + (c - e) * M := by
      rw [hM, mul_sum, ← sum_add_distrib]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [t1, t2] at t3
    have := (mul_eq_zero.mp (by linarith : (c - e) * M = 0)).resolve_right M0.ne'
    linarith
  have rr : ∀ x y, rel R x y * rel R x y = rel R x y := fun x y => by
    unfold rel; split_ifs <;> norm_num
  refine ⟨fun x y => rel R x y * (a x + b y - c), fun x y => mul_nonneg (rel_nonneg R x y) ?_,
    fun x y h => ?_, fun x => ?_, fun y => ?_, ?_⟩
  · have h1 : a x - c = need q R b x := by rw [ha, next]; ring
    have := need_nonneg hq hr hb b1 x
    have := hb y
    linarith
  · by_contra h'
    exact h (by simp [rel, h'])
  · rw [← eq1 x]
    exact sum_congr rfl fun y _ => by ring
  · rw [← eq2 y, hce]
    exact sum_congr rfl fun x _ => by ring
  · have t : ∑ x, ∑ y, p x * q y * (rel R x y * (a x + b y - c)) ^ 2 =
        ∑ x, p x * a x * ∑ y, q y * rel R x y * (a x + b y - c) +
          ∑ y, q y * b y * ∑ x, p x * rel R x y * (a x + b y - e) -
          c * ∑ x, p x * ∑ y, q y * rel R x y * (a x + b y - c) := by
      rw [← hce]
      simp only [mul_sum]
      rw [sum_comm (s := (univ : Finset Y)), ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_pow, pow_two (rel R x y), rr]
      ring
    rw [t]
    simp only [eq1, eq2, mul_one, a1, b1, p1]
    linarith

/-- One side of the component has probability less than `1 / 2`. -/
theorem exists_small {p : X → ℝ} {q : Y → ℝ} {A : X → Prop} {B : Y → Prop} {C : X → Y → Prop}
    (hp : ∀ x, 0 ≤ p x) (p1 : ∑ x, p x = 1) (hq : ∀ y, 0 ≤ q y) (q1 : ∑ y, q y = 1)
    (hr : ∀ x, ∑ y, (if C x y then q y else 0) ≤ 1 / 2)
    (heavy : 1 < ∑ x, (if A x then p x else 0) + ∑ y, if B y then q y else 0)
    (small : ∑ x, (if A x then p x else 0) < 1 / 2) :
    ∃ h : X → Y → ℝ, (∀ x y, 0 ≤ h x y) ∧ (∀ x y, h x y ≠ 0 → (A x ∨ B y) ∧ ¬(A x ∧ B y ∧ C x y)) ∧
      (∀ x, ∑ y, q y * h x y = 1) ∧ (∀ y, ∑ x, p x * h x y = 1) ∧
      ∑ x, ∑ y, p x * q y * h x y ^ 2 ≤ 2 := by
  set α := ∑ x, (if A x then p x else 0) with hα
  set β := ∑ y, (if B y then q y else 0) with hβ
  have β1 : β ≤ 1 := by
    rw [hβ, ← q1]
    exact sum_le_sum fun y _ => by split_ifs <;> [exact le_rfl; exact hq y]
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - β := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by linarith
  have ua : u < α := by linarith
  have a0 : 0 < α := by linarith
  have a1 : 0 < 1 - α := by linarith
  have v0 : 0 < 1 / 2 - u := by linarith
  have outA : ∑ x, (if A x then 0 else p x) = 1 - α := by
    rw [hα, ← p1, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> ring
  have outB : ∑ y, (if B y then 0 else q y) = u := by
    rw [hu, hβ, ← q1, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by split_ifs <;> ring
  -- the mass of the labels of `B` allowed with `x`
  let σ : X → ℝ := fun x => ∑ y, if B y ∧ ¬C x y then q y else 0
  have hσ : ∀ x, 1 / 2 - u ≤ σ x := fun x => by
    have h1 : β ≤ σ x + ∑ y, (if C x y then q y else 0) := by
      rw [hβ, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      have := hq y
      by_cases h1 : B y <;> by_cases h2 : C x y <;> simp [h1, h2, this]
    linarith [hr x]
  have σ0 : ∀ x, 0 < σ x := fun x => v0.trans_le (hσ x)
  let τ : X → ℝ := fun x => (1 - u / α) / σ x
  have r0 : 0 ≤ 1 - u / α := sub_nonneg.mpr ((div_le_one a0).mpr ua.le)
  have τ0 : ∀ x, 0 ≤ τ x := fun x => div_nonneg r0 (σ0 x).le
  have τσ : ∀ x, σ x * τ x = 1 - u / α := fun x => mul_div_cancel₀ _ (σ0 x).ne'
  have ττ : ∀ x, τ x ≤ (1 - u / α) / (1 / 2 - u) := fun x =>
    div_le_div_of_nonneg_left r0 v0 (hσ x)
  let k : Y → ℝ := fun y => ∑ x, if A x ∧ ¬C x y then p x * τ x else 0
  have αu : α * (1 - u / α) = α - u := by field_simp
  have k1 : ∀ y, k y ≤ 1 := fun y => by
    have h1 : k y ≤ ∑ x, (if A x then p x else 0) * ((1 - u / α) / (1 / 2 - u)) := by
      refine sum_le_sum fun x _ => ?_
      have h2 := mul_le_mul_of_nonneg_left (ττ x) (hp x)
      have h3 := mul_nonneg (hp x) (div_nonneg r0 v0.le)
      by_cases h4 : A x <;> by_cases h5 : C x y <;> simp only [h4, h5, true_and, false_and,
        not_true, not_false_iff, ite_true, ite_false, zero_mul, le_refl, h2, h3]
    refine h1.trans ?_
    rw [← sum_mul, ← hα, ← mul_div_assoc, αu, div_le_one v0]
    linarith
  have k0 : ∀ y, 0 ≤ k y := fun y => sum_nonneg fun x _ => by
    split_ifs
    exacts [mul_nonneg (hp x) (τ0 x), le_rfl]
  have qk : ∑ y, (if B y then q y * k y else 0) = α - u := by
    calc _ = ∑ y, ∑ x, (if A x then p x * τ x else 0) * (if B y ∧ ¬C x y then q y else 0) := by
          refine sum_congr rfl fun y _ => ?_
          by_cases h1 : B y
          · simp only [h1, ite_true, true_and, k, mul_sum]
            refine sum_congr rfl fun x _ => ?_
            by_cases h2 : A x <;> by_cases h3 : C x y <;> simp [h2, h3]
            ring
          · simp [h1]
      _ = ∑ x, (if A x then p x * τ x else 0) * σ x := by
          rw [sum_comm]
          exact sum_congr rfl fun x _ => by rw [mul_sum]
      _ = ∑ x, (if A x then p x else 0) * (1 - u / α) := by
          refine sum_congr rfl fun x _ => ?_
          rw [← τσ x]
          split_ifs <;> ring
      _ = _ := by rw [← sum_mul, ← hα, αu]
  let h : X → Y → ℝ := fun x y =>
    if A x then (if B y then (if C x y then 0 else τ x) else 1 / α)
      else if B y then (1 - k y) / (1 - α) else 0
  have h0 : ∀ x y, 0 ≤ h x y := fun x y => by
    simp only [h]
    split_ifs
    exacts [le_rfl, τ0 x, by positivity, div_nonneg (sub_nonneg.mpr (k1 y)) a1.le, le_rfl]
  have row : ∀ x, ∑ y, q y * h x y = 1 := by
    intro x
    by_cases hA : A x
    · calc _ = ∑ y, ((if B y ∧ ¬C x y then q y else 0) * τ x +
            (if B y then 0 else q y) * (1 / α)) := by
            refine sum_congr rfl fun y _ => ?_
            by_cases h1 : B y <;> by_cases h2 : C x y <;> simp [h, hA, h1, h2]
        _ = σ x * τ x + u * (1 / α) := by
            rw [sum_add_distrib, ← sum_mul, ← sum_mul, outB]
        _ = 1 := by rw [τσ]; ring
    · calc _ = ∑ y, ((if B y then q y else 0) - if B y then q y * k y else 0) * (1 / (1 - α)) := by
            refine sum_congr rfl fun y _ => ?_
            by_cases h1 : B y
            · simp only [h, hA, h1, ite_true, ite_false]; ring
            · simp [h, hA, h1]
        _ = 1 := by
            rw [← sum_mul, sum_sub_distrib, qk, ← hβ, show β - (α - u) = 1 - α by linarith,
              mul_one_div, div_self a1.ne']
  have col : ∀ y, ∑ x, p x * h x y = 1 := by
    intro y
    by_cases hB : B y
    · calc _ = ∑ x, ((if A x ∧ ¬C x y then p x * τ x else 0) +
            (if A x then 0 else p x) * ((1 - k y) / (1 - α))) := by
            refine sum_congr rfl fun x _ => ?_
            by_cases h1 : A x <;> by_cases h2 : C x y <;> simp [h, hB, h1, h2]
        _ = k y + (1 - α) * ((1 - k y) / (1 - α)) := by
            rw [sum_add_distrib, ← sum_mul, outA]
        _ = 1 := by rw [mul_div_cancel₀ _ a1.ne']; ring
    · calc _ = ∑ x, (if A x then p x else 0) * (1 / α) := by
            refine sum_congr rfl fun x _ => ?_
            by_cases h1 : A x <;> simp [h, hB, h1]
        _ = 1 := by rw [← sum_mul, ← hα, mul_one_div, div_self a0.ne']
  refine ⟨h, h0, fun x y hxy => ?_, row, col, ?_⟩
  · by_cases h1 : A x <;> by_cases h2 : B y <;> by_cases h3 : C x y <;>
      simp [h, h1, h2, h3] at hxy ⊢
  -- the square of the density, in three blocks
  have t : ∀ x y, p x * q y * h x y ^ 2 ≤
      (if A x then p x else 0) * (1 / α ^ 2) * (if B y then 0 else q y) +
      (if A x then p x else 0) * ((1 - u / α) / (1 / 2 - u) * τ x) *
        (if B y ∧ ¬C x y then q y else 0) +
      (if A x then 0 else p x) * (1 / (1 - α)) * (q y * h x y) := by
    intro x y
    by_cases h1 : A x
    · by_cases h2 : B y
      · by_cases h3 : C x y
        · simp [h, h1, h2, h3]
        · have e := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ττ x) (τ0 x))
            (mul_nonneg (hp x) (hq y))
          simp only [h, h1, h2, h3, ite_true, ite_false, not_false_iff, and_self, mul_zero,
            zero_mul, zero_add, add_zero]
          linarith
      · simp only [h, h1, h2, ite_true, ite_false, false_and, mul_zero, zero_mul, add_zero]
        exact le_of_eq (by ring)
    · by_cases h2 : B y
      · have e : h x y ≤ 1 / (1 - α) := by
          simp only [h, h1, h2, ite_true, ite_false]
          exact div_le_div_of_nonneg_right (by linarith [k0 y]) a1.le
        have e2 := mul_le_mul_of_nonneg_left e (mul_nonneg (mul_nonneg (hp x) (hq y)) (h0 x y))
        simp only [h1, ite_false, zero_mul, zero_add]
        linarith
      · simp [h, h1, h2]
  calc _ ≤ ∑ x, ∑ y, _ := sum_le_sum fun x _ => sum_le_sum fun y _ => t x y
    _ = ∑ x, ((if A x then p x else 0) * (1 / α ^ 2) * u +
          (if A x then p x else 0) * ((1 - u / α) / (1 / 2 - u) * τ x) * σ x +
          (if A x then 0 else p x) * (1 / (1 - α)) * 1) := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, outB, row]
    _ = ∑ x, ((if A x then p x else 0) * (u / α ^ 2 + (1 - u / α) ^ 2 / (1 / 2 - u)) +
          (if A x then 0 else p x) * (1 / (1 - α))) := by
        refine sum_congr rfl fun x _ => ?_
        have e := τσ x
        rw [show (if A x then p x else 0) * ((1 - u / α) / (1 / 2 - u) * τ x) * σ x =
          (if A x then p x else 0) * ((1 - u / α) / (1 / 2 - u) * (σ x * τ x)) by ring, e]
        ring
    _ = α * (u / α ^ 2 + (1 - u / α) ^ 2 / (1 / 2 - u)) + 1 := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← hα, outA, mul_one_div, div_self a1.ne']
    _ ≤ 2 := by
        have e : α * (u / α ^ 2 + (1 - u / α) ^ 2 / (1 / 2 - u)) =
            (u * (1 / 2 - u) + (α - u) ^ 2) / (α * (1 / 2 - u)) := by
          have ha := a0.ne'
          have hv := v0.ne'
          generalize 1 / 2 - u = v at hv ⊢
          field_simp
        have e2 : (u * (1 / 2 - u) + (α - u) ^ 2) / (α * (1 / 2 - u)) ≤ 1 := by
          rw [div_le_one (mul_pos a0 v0)]
          have := mul_nonneg (sub_nonneg.mpr ua.le) (by linarith : 0 ≤ 1 / 2 - α)
          linarith
        rw [e]
        linarith

/-- **The joint law of two rows that share a heavy component.** -/
theorem exists_density {p : X → ℝ} {q : Y → ℝ} {A : X → Prop} {B : Y → Prop} {C : X → Y → Prop}
    (hp : ∀ x, 0 ≤ p x) (p1 : ∑ x, p x = 1) (hq : ∀ y, 0 ≤ q y) (q1 : ∑ y, q y = 1)
    (hr : ∀ x, ∑ y, (if C x y then q y else 0) ≤ 1 / 2)
    (hc : ∀ y, ∑ x, (if C x y then p x else 0) ≤ 1 / 2)
    (heavy : 1 < ∑ x, (if A x then p x else 0) + ∑ y, if B y then q y else 0) :
    ∃ h : X → Y → ℝ, (∀ x y, 0 ≤ h x y) ∧ (∀ x y, h x y ≠ 0 → (A x ∨ B y) ∧ ¬(A x ∧ B y ∧ C x y)) ∧
      (∀ x, ∑ y, q y * h x y = 1) ∧ (∀ y, ∑ x, p x * h x y = 1) ∧
      ∑ x, ∑ y, p x * q y * h x y ^ 2 ≤ 2 := by
  by_cases ha : ∑ x, (if A x then p x else 0) < 1 / 2
  · exact exists_small hp p1 hq q1 hr heavy ha
  by_cases hb : ∑ y, (if B y then q y else 0) < 1 / 2
  · obtain ⟨h, h0, h1, h2, h3, h4⟩ := exists_small (A := B) (B := A) (C := fun y x => C x y)
      hq q1 hp p1 hc (by linarith) hb
    refine ⟨fun x y => h y x, fun x y => h0 y x, fun x y hxy => ?_, h3, h2, ?_⟩
    · obtain ⟨a, b⟩ := h1 y x hxy
      exact ⟨a.symm, fun c => b ⟨c.2.1, c.1, c.2.2⟩⟩
    · rw [sum_comm]
      exact (sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring).trans_le h4
  push Not at ha hb
  refine exists_additive (R := fun x y => (A x ∨ B y) ∧ ¬(A x ∧ B y ∧ C x y)) hp p1 hq q1
    (fun x => ?_) fun y => ?_
  · by_cases h1 : A x
    · have : ∑ y, q y ≤ ∑ y, q y * rel (fun x y => (A x ∨ B y) ∧ ¬(A x ∧ B y ∧ C x y)) x y +
          ∑ y, (if C x y then q y else 0) := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun y _ => ?_
        have := hq y
        by_cases h2 : B y <;> by_cases h3 : C x y <;> simp [rel, h1, h2, h3, this]
      linarith [hr x]
    · refine hb.trans (le_of_eq (sum_congr rfl fun y _ => ?_))
      by_cases h2 : B y <;> simp [rel, h1, h2]
  · by_cases h1 : B y
    · have : ∑ x, p x ≤ ∑ x, p x * rel (fun x y => (A x ∨ B y) ∧ ¬(A x ∧ B y ∧ C x y)) x y +
          ∑ x, (if C x y then p x else 0) := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun x _ => ?_
        have := hp x
        by_cases h2 : A x <;> by_cases h3 : C x y <;> simp [rel, h1, h2, h3, this]
      linarith [hc y]
    · refine ha.trans (le_of_eq (sum_congr rfl fun x _ => ?_))
      by_cases h2 : A x <;> simp [rel, h1, h2]

end WeightedClasses

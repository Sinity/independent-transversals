import Mathlib

/-!
# One link between two rows: the additive coupling

Two rows `X`, `Y` carry probability weights `α`, `β`, and `C x y` says that the labels `x` and `y`
are in conflict. Every label forbids at most half of the other row. `exists_pot` gives nonnegative
functions `h`, `z` and a constant `c` such that the density `(1 - B) (h + z + c)`, where `B` is the
indicator of conflict, has all row and column means one.
-/

namespace Thick
open Finset
open scoped Classical
noncomputable section

/-- Two rows with probability weights and a conflict relation. -/
structure Link (X Y : Type*) [Fintype X] [Fintype Y] where
  α : X → ℝ
  β : Y → ℝ
  C : X → Y → Prop
  α0 : ∀ x, 0 ≤ α x
  β0 : ∀ y, 0 ≤ β y
  α1 : ∑ x, α x = 1
  β1 : ∑ y, β y = 1
  hu : ∀ x, ∑ y, β y * (if C x y then 1 else 0) ≤ 1 / 2
  hv : ∀ y, ∑ x, α x * (if C x y then 1 else 0) ≤ 1 / 2

namespace Link
variable {X Y : Type*} [Fintype X] [Fintype Y] (L : Link X Y)

/-- indicator of conflict -/
def B (x : X) (y : Y) : ℝ := if L.C x y then 1 else 0
/-- mass of the other row that `x` forbids -/
def u (x : X) : ℝ := ∑ y, L.β y * L.B x y
/-- mass of the first row that `y` forbids -/
def v (y : Y) : ℝ := ∑ x, L.α x * L.B x y

/-- the link read in the other direction -/
def swap : Link Y X where
  α := L.β
  β := L.α
  C := fun y x => L.C x y
  α0 := L.β0
  β0 := L.α0
  α1 := L.β1
  β1 := L.α1
  hu := L.hv
  hv := L.hu

lemma B0 (x : X) (y : Y) : 0 ≤ L.B x y := by unfold B; split_ifs <;> norm_num
lemma B1 (x : X) (y : Y) : L.B x y ≤ 1 := by unfold B; split_ifs <;> norm_num
lemma BB (x : X) (y : Y) : L.B x y * L.B x y = L.B x y := by unfold B; split_ifs <;> norm_num
lemma u0 (x : X) : 0 ≤ L.u x := sum_nonneg fun y _ => mul_nonneg (L.β0 y) (L.B0 x y)
lemma v0 (y : Y) : 0 ≤ L.v y := sum_nonneg fun x _ => mul_nonneg (L.α0 x) (L.B0 x y)
lemma u_le (x : X) : L.u x ≤ 1 / 2 := L.hu x
lemma v_le (y : Y) : L.v y ≤ 1 / 2 := L.hv y

/-- The potentials of the additive coupling. -/
structure Pot where
  h : X → ℝ
  z : Y → ℝ
  c : ℝ
  h0 : ∀ x, 0 ≤ h x
  z0 : ∀ y, 0 ≤ z y
  c0 : 0 ≤ c
  eh : ∀ x, h x * (1 - L.u x) = ∑ y, L.β y * L.B x y * (z y + c)
  ez : ∀ y, z y * (1 - L.v y) = ∑ x, L.α x * L.B x y * (h x + c)
  sh : ∑ x, L.α x * h x = 1 - c
  sz : ∑ y, L.β y * z y = 1 - c

variable {L} in
def Pot.swap (P : L.Pot) : L.swap.Pot where
  h := P.z
  z := P.h
  c := P.c
  h0 := P.z0
  z0 := P.h0
  c0 := P.c0
  eh := P.ez
  ez := P.eh
  sh := P.sz
  sz := P.sh

/-! ### Existence -/

/-- the averaging operator over the conflicts -/
def T : (X ⊕ Y → ℝ) →ₗ[ℝ] (X ⊕ Y → ℝ) where
  toFun g := Sum.elim (fun x => (∑ y, L.β y * L.B x y * g (Sum.inr y)) / (1 - L.u x))
    (fun y => (∑ x, L.α x * L.B x y * g (Sum.inl x)) / (1 - L.v y))
  map_add' g g' := by
    ext i; rcases i with x | y <;> simp [mul_add, sum_add_distrib, add_div]
  map_smul' r g := by
    ext i
    rcases i with x | y
    · simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inl, RingHom.id_apply]
      rw [← mul_div_assoc, mul_sum]; congr 1; exact sum_congr rfl fun y _ => by ring
    · simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inr, RingHom.id_apply]
      rw [← mul_div_assoc, mul_sum]; congr 1; exact sum_congr rfl fun x _ => by ring

lemma T_inl (g : X ⊕ Y → ℝ) (x : X) :
    L.T g (Sum.inl x) * (1 - L.u x) = ∑ y, L.β y * L.B x y * g (Sum.inr y) := by
  have := L.u_le x
  exact div_mul_cancel₀ _ (by linarith)

lemma T_inr (g : X ⊕ Y → ℝ) (y : Y) :
    L.T g (Sum.inr y) * (1 - L.v y) = ∑ x, L.α x * L.B x y * g (Sum.inl x) := by
  have := L.v_le y
  exact div_mul_cancel₀ _ (by linarith)

/-- A lower bound `m ≤ 0` for `g` is a lower bound for `T g`. -/
lemma T_lower {g : X ⊕ Y → ℝ} {m : ℝ} (hm : m ≤ 0) (hg : ∀ i, m ≤ g i) (i : X ⊕ Y) :
    m ≤ L.T g i := by
  rcases i with x | y
  · have h1 := L.u_le x
    have h2 : L.u x * m ≤ ∑ y, L.β y * L.B x y * g (Sum.inr y) := by
      unfold u; rw [sum_mul]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg _) (mul_nonneg (L.β0 y) (L.B0 x y))
    rw [← L.T_inl] at h2
    by_contra hc
    push Not at hc
    nlinarith [L.u0 x, mul_pos (sub_pos.2 hc) (show 0 < 1 - L.u x by linarith)]
  · have h1 := L.v_le y
    have h2 : L.v y * m ≤ ∑ x, L.α x * L.B x y * g (Sum.inl x) := by
      unfold v; rw [sum_mul]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg _) (mul_nonneg (L.α0 x) (L.B0 x y))
    rw [← L.T_inr] at h2
    by_contra hc
    push Not at hc
    nlinarith [L.v0 y, mul_pos (sub_pos.2 hc) (show 0 < 1 - L.v y by linarith)]

include L in
lemma nonempty_left : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := L.α1
  simp at this

/-- If `g = r + q T g` with `r ≥ 0` and `0 ≤ q < 1`, then `g ≥ 0`. -/
lemma fixed_nonneg {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 ≤ r) {g : X ⊕ Y → ℝ}
    (hg : ∀ i, g i = r + q * L.T g i) (i : X ⊕ Y) : 0 ≤ g i := by
  have := L.nonempty_left
  obtain ⟨j, _, hj⟩ := exists_min_image univ g ⟨i, mem_univ i⟩
  refine le_trans ?_ (hj i (mem_univ i))
  by_contra hc
  push Not at hc
  have h1 := L.T_lower hc.le (fun k => hj k (mem_univ k)) j
  have h2 := hg j
  nlinarith

lemma exists_fixed {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ g : X ⊕ Y → ℝ, ∀ i, g i = 1 + q * L.T g i := by
  let Φ : (X ⊕ Y → ℝ) →ₗ[ℝ] (X ⊕ Y → ℝ) := LinearMap.id - q • L.T
  have inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have h1 : ∀ i, g i = 0 + q * L.T g i := fun i => by
      have := congrFun hg i
      simp only [Φ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      linarith
    have h2 : ∀ i, (-g) i = 0 + q * L.T (-g) i := fun i => by
      rw [map_neg, Pi.neg_apply, Pi.neg_apply, h1 i]
      rw [show L.T g i = L.T g i from rfl]; ring
    ext i
    have h3 := L.fixed_nonneg hq0 hq1 le_rfl h1 i
    have h4 := L.fixed_nonneg hq0 hq1 le_rfl h2 i
    simp only [Pi.neg_apply] at h4
    simp only [Pi.zero_apply]; linarith
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective.1 inj) (fun _ => 1)
  refine ⟨g, fun i => ?_⟩
  have := congrFun hg i
  simp only [Φ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at this
  linarith

/-- the box in which the potentials are found -/
def box (X Y : Type*) : Set ((X → ℝ) × (Y → ℝ) × ℝ) :=
  Set.Icc (fun _ => 0) (fun _ => 3) ×ˢ (Set.Icc (fun _ => 0) (fun _ => 3) ×ˢ Set.Icc 0 1)

/-- the total error in the equations -/
def err (p : (X → ℝ) × (Y → ℝ) × ℝ) : ℝ :=
  ∑ x, |p.1 x * (1 - L.u x) - ∑ y, L.β y * L.B x y * (p.2.1 y + p.2.2)| +
  ∑ y, |p.2.1 y * (1 - L.v y) - ∑ x, L.α x * L.B x y * (p.1 x + p.2.2)| +
  |∑ x, L.α x * p.1 x - (1 - p.2.2)|

lemma approx {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ p ∈ box X Y, L.err p ≤ (1 - q) * (3 * (Fintype.card X + Fintype.card Y)) := by
  obtain ⟨g, hg⟩ := L.exists_fixed hq0 hq1
  have g0 := L.fixed_nonneg hq0 hq1 zero_le_one hg
  have g1 : ∀ i, 1 ≤ g i := fun i => by
    have := L.T_lower le_rfl g0 i
    rw [hg i]; nlinarith
  set M := ∑ x, L.α x * g (Sum.inl x) with hM
  have M1 : 1 ≤ M := by
    rw [← L.α1, hM]
    exact sum_le_sum fun x _ => by nlinarith [L.α0 x, g1 (Sum.inl x)]
  have M0 : 0 < M := by linarith
  let c := 1 / M
  let h : X → ℝ := fun x => (g (Sum.inl x) - 1) / M
  let z : Y → ℝ := fun y => (g (Sum.inr y) - 1) / M
  have c0 : 0 ≤ c := by positivity
  have c1 : c ≤ 1 := by rw [div_le_one M0]; exact M1
  have hc : ∀ x, h x + c = g (Sum.inl x) / M := fun x => by simp only [h, c]; ring
  have zc : ∀ y, z y + c = g (Sum.inr y) / M := fun y => by simp only [z, c]; ring
  have eh : ∀ x, h x * (1 - L.u x) = q * ∑ y, L.β y * L.B x y * (z y + c) := fun x => by
    simp only [zc]
    have e : ∑ y, L.β y * L.B x y * (g (Sum.inr y) / M)
        = (L.T g (Sum.inl x) * (1 - L.u x)) / M := by
      rw [L.T_inl, sum_div]; exact sum_congr rfl fun y _ => by ring
    rw [e]; simp only [h]; rw [hg (Sum.inl x)]; ring
  have ez : ∀ y, z y * (1 - L.v y) = q * ∑ x, L.α x * L.B x y * (h x + c) := fun y => by
    simp only [hc]
    have e : ∑ x, L.α x * L.B x y * (g (Sum.inl x) / M)
        = (L.T g (Sum.inr y) * (1 - L.v y)) / M := by
      rw [L.T_inr, sum_div]; exact sum_congr rfl fun x _ => by ring
    rw [e]; simp only [z]; rw [hg (Sum.inr y)]; ring
  have h0 : ∀ x, 0 ≤ h x := fun x => div_nonneg (by linarith [g1 (Sum.inl x)]) M0.le
  have z0 : ∀ y, 0 ≤ z y := fun y => div_nonneg (by linarith [g1 (Sum.inr y)]) M0.le
  have shc : ∑ x, L.α x * (h x + c) = 1 := by
    simp only [hc]
    rw [show ∑ x, L.α x * (g (Sum.inl x) / M) = M / M by
      rw [hM, sum_div]; exact sum_congr rfl fun x _ => by ring]
    exact div_self M0.ne'
  have sh : ∑ x, L.α x * h x = 1 - c := by
    have : ∑ x, L.α x * (h x + c) = ∑ x, L.α x * h x + c := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, L.α1, one_mul]
    linarith
  have sB1 : ∀ y, ∑ x, L.α x * L.B x y * (h x + c) ≤ 1 := fun y => by
    rw [← shc]
    refine sum_le_sum fun x _ => ?_
    have := mul_nonneg (L.α0 x) (add_nonneg (h0 x) c0)
    nlinarith [L.B1 x y]
  have sB0 : ∀ y, 0 ≤ ∑ x, L.α x * L.B x y * (h x + c) := fun y =>
    sum_nonneg fun x _ => mul_nonneg (mul_nonneg (L.α0 x) (L.B0 x y)) (add_nonneg (h0 x) c0)
  have z2 : ∀ y, z y ≤ 2 := fun y => by
    have h1 := ez y; have h2 := L.v_le y; have h3 := sB1 y; have h4 := sB0 y
    nlinarith [z0 y]
  have sA3 : ∀ x, ∑ y, L.β y * L.B x y * (z y + c) ≤ 3 * L.u x := fun x => by
    unfold u; rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    have := mul_nonneg (L.β0 y) (L.B0 x y)
    nlinarith [z2 y]
  have sA0 : ∀ x, 0 ≤ ∑ y, L.β y * L.B x y * (z y + c) := fun x =>
    sum_nonneg fun y _ => mul_nonneg (mul_nonneg (L.β0 y) (L.B0 x y)) (add_nonneg (z0 y) c0)
  have h3 : ∀ x, h x ≤ 3 := fun x => by
    have h1 := eh x; have h2 := L.u_le x; have h4 := sA3 x; have h5 := sA0 x
    by_contra hh
    push Not at hh
    nlinarith
  refine ⟨(h, z, c), ⟨⟨h0, h3⟩, ⟨z0, fun y => (z2 y).trans (by norm_num)⟩, c0, c1⟩, ?_⟩
  unfold err
  simp only [sh, sub_self, abs_zero, add_zero]
  have t1 : ∀ x ∈ univ, |h x * (1 - L.u x) - ∑ y, L.β y * L.B x y * (z y + c)| ≤ (1 - q) * 3 := by
    intro x _
    rw [eh x, abs_le]
    have := sA3 x; have := sA0 x; have := L.u_le x
    constructor <;> nlinarith
  have t2 : ∀ y ∈ univ, |z y * (1 - L.v y) - ∑ x, L.α x * L.B x y * (h x + c)| ≤ (1 - q) * 3 := by
    intro y _
    rw [ez y, abs_le]
    have := sB1 y; have := sB0 y
    constructor <;> nlinarith
  have r1 := sum_le_sum t1
  have r2 := sum_le_sum t2
  simp only [sum_const, card_univ, nsmul_eq_mul] at r1 r2
  calc _ ≤ _ := add_le_add r1 r2
    _ = _ := by ring

theorem exists_pot : Nonempty L.Pot := by
  have hcomp : IsCompact (box X Y) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcont : Continuous L.err := by unfold err; fun_prop
  obtain ⟨p0, hp0, _⟩ := L.approx le_rfl zero_lt_one
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn ⟨p0, hp0⟩ hcont.continuousOn
  have hz : L.err p ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set K : ℝ := 3 * (Fintype.card X + Fintype.card Y) with hK
    have K0 : 0 ≤ K := by positivity
    obtain ⟨p', hp', he⟩ := L.approx (q := 1 - min 1 (ε / (K + 1)))
      (by linarith [min_le_left 1 (ε / (K + 1))])
      (by have : 0 < min 1 (ε / (K + 1)) := lt_min one_pos (by positivity)
          linarith)
    have h1 : L.err p ≤ L.err p' := hmin hp'
    have h2 : min 1 (ε / (K + 1)) * K ≤ ε := by
      calc _ ≤ ε / (K + 1) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) K0
        _ ≤ ε / (K + 1) * (K + 1) := by gcongr; linarith
        _ = ε := by field_simp
    have h3 : L.err p' ≤ min 1 (ε / (K + 1)) * K := by
      refine he.trans (le_of_eq ?_); ring
    linarith
  obtain ⟨⟨h0, h3⟩, ⟨z0, z3⟩, c0, c1⟩ := hp
  unfold err at hz
  have n1 := sum_nonneg fun x (_ : x ∈ univ) =>
    abs_nonneg (p.1 x * (1 - L.u x) - ∑ y, L.β y * L.B x y * (p.2.1 y + p.2.2))
  have n2 := sum_nonneg fun y (_ : y ∈ univ) =>
    abs_nonneg (p.2.1 y * (1 - L.v y) - ∑ x, L.α x * L.B x y * (p.1 x + p.2.2))
  have n3 := abs_nonneg (∑ x, L.α x * p.1 x - (1 - p.2.2))
  have e1 := (sum_eq_zero_iff_of_nonneg fun x (_ : x ∈ univ) => abs_nonneg _).1
    (le_antisymm (by linarith) n1)
  have e2 := (sum_eq_zero_iff_of_nonneg fun y (_ : y ∈ univ) => abs_nonneg _).1
    (le_antisymm (by linarith) n2)
  have e3 : |∑ x, L.α x * p.1 x - (1 - p.2.2)| = 0 := le_antisymm (by linarith) n3
  have eh : ∀ x, p.1 x * (1 - L.u x) = ∑ y, L.β y * L.B x y * (p.2.1 y + p.2.2) := fun x =>
    sub_eq_zero.1 (abs_eq_zero.1 (e1 x (mem_univ x)))
  have ez : ∀ y, p.2.1 y * (1 - L.v y) = ∑ x, L.α x * L.B x y * (p.1 x + p.2.2) := fun y =>
    sub_eq_zero.1 (abs_eq_zero.1 (e2 y (mem_univ y)))
  have sh : ∑ x, L.α x * p.1 x = 1 - p.2.2 := sub_eq_zero.1 (abs_eq_zero.1 e3)
  refine ⟨⟨p.1, p.2.1, p.2.2, h0, z0, c0, eh, ez, sh, ?_⟩⟩
  -- the two means agree
  have a1 : ∑ x, L.α x * (p.1 x * (1 - L.u x)) = ∑ y, L.β y * L.v y * (p.2.1 y + p.2.2) := by
    simp only [eh, v, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
  have a2 : ∑ y, L.β y * (p.2.1 y * (1 - L.v y)) = ∑ x, L.α x * L.u x * (p.1 x + p.2.2) := by
    simp only [ez, u, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
  have a3 : ∑ y, L.β y * L.v y = ∑ x, L.α x * L.u x := by
    simp only [u, v, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
  have b1 : ∑ x, L.α x * (p.1 x * (1 - L.u x))
      = ∑ x, L.α x * p.1 x - ∑ x, L.α x * L.u x * p.1 x := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  have b2 : ∑ y, L.β y * (p.2.1 y * (1 - L.v y))
      = ∑ y, L.β y * p.2.1 y - ∑ y, L.β y * L.v y * p.2.1 y := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  have b3 : ∑ y, L.β y * L.v y * (p.2.1 y + p.2.2)
      = ∑ y, L.β y * L.v y * p.2.1 y + (∑ y, L.β y * L.v y) * p.2.2 := by
    rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
  have b4 : ∑ x, L.α x * L.u x * (p.1 x + p.2.2)
      = ∑ x, L.α x * L.u x * p.1 x + (∑ x, L.α x * L.u x) * p.2.2 := by
    rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [a3] at b3
  linarith

end Link
end
end Thick

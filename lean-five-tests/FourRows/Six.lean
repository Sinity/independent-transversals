import FourRows.Mix

/-! The mixed class: its exact margin, six tests, and why five cannot suffice. -/

namespace FourRows

open Finset

/-- A half-unit graph with `n` labels per row beside `r` disjoint four-cliques, row mass two. -/
structure Mix where
  n : ℕ
  r : ℕ
  total : 3 * n + 2 * r = 12
  graph : SimpleGraph (Fin 4 × Fin n)
  dec : DecidableRel graph.Adj
  rows : Rows graph
  deg : ∀ v, graph.degree v ≤ 2

attribute [instance] Mix.dec

namespace Mix

variable (X : Mix)

/-- The whole weighted graph. -/
abbrev whole : SimpleGraph (Fin 4 × (Fin X.n ⊕ Fin X.r)) := joined X.graph X.r

noncomputable def E : ℝ := wE X.whole mass
noncomputable def W : ℝ := wW X.whole mass
noncomputable def T : ℝ := wT X.whole mass
noncomputable def H : ℝ := wH X.whole mass
noncomputable def Z : ℝ := wZ X.whole mass
noncomputable def L : ℝ := wL X.whole mass
noncomputable def P : ℝ := wP X.whole mass
noncomputable def Δ : ℝ := 4 - X.E

theorem cases : (X.n = 4 ∧ X.r = 0) ∨ (X.n = 2 ∧ X.r = 3) ∨ (X.n = 0 ∧ X.r = 6) := by
  have := X.total; omega

theorem row_mass : ∑ a : Fin X.n ⊕ Fin X.r, mass a = 2 := by
  have : (3 * X.n + 2 * X.r : ℝ) = 12 := by exact_mod_cast X.total
  simp [Fintype.sum_sum_type, mass]
  linarith

theorem stars : Stars X.whole := by
  have ll : ∀ i j a b, e X.whole i j (.inl a) (.inl b) = e X.graph i j a b := fun _ _ _ _ => rfl
  have lr : ∀ i j a b, e X.whole i j (.inl a) (.inr b) = 0 := fun _ _ _ _ => rfl
  have rl : ∀ i j a b, e X.whole i j (.inr a) (.inl b) = 0 := fun _ _ _ _ => rfl
  have rr : ∀ i j, i ≠ j → ∀ a b, e X.whole i j (.inr a) (.inr b) = if a = b then 1 else 0 :=
    fun i j h a b => if_congr (and_iff_right h) rfl rfl
  intro f
  rcases f 0 with a | a <;> rcases f 1 with b | b <;> rcases f 2 with c | c <;>
    rcases f 3 with g | g
  · left
    simp only [ll]
    have s0 := star X.rows X.deg (i := 0) (j := 1) (k := 2) (l := 3) (by decide) a b c g
    have s1 := star X.rows X.deg (i := 1) (j := 0) (k := 2) (l := 3) (by decide) b a c g
    have s2 := star X.rows X.deg (i := 2) (j := 0) (k := 1) (l := 3) (by decide) c a b g
    have s3 := star X.rows X.deg (i := 3) (j := 0) (k := 1) (l := 2) (by decide) g a b c
    rw [e_symm _ 1 0] at s1
    rw [e_symm _ 2 0, e_symm _ 2 1] at s2
    rw [e_symm _ 3 0, e_symm _ 3 1, e_symm _ 3 2] at s3
    exact ⟨s0, s1, s2, s3⟩
  all_goals try (left; simp only [lr, rl, mul_zero, zero_mul, and_self]; done)
  rw [rr 0 1 (by decide), rr 0 2 (by decide), rr 0 3 (by decide), rr 1 2 (by decide),
    rr 1 3 (by decide), rr 2 3 (by decide)]
  by_cases h1 : a = b
  · subst h1
    by_cases h2 : a = c
    · subst h2
      by_cases h3 : a = g
      · subst h3; right; simp
      · left; simp [h3]
    · by_cases h3 : a = g
      · subst h3; left; simp [h2, Ne.symm h2]
      · left; simp [h2, h3]
  · by_cases h2 : a = c
    · subst h2
      left; simp [h1, Ne.symm h1]
      intro _ _ _; simp_all
    · left
      by_cases h3 : b = c
      · subst h3; simp [h1]
        intro _ _; simp_all
      · simp [h1, h2, h3]
        intro _ _ _; simp_all

theorem star0 (a b c g : Fin X.n) :
    (e X.graph 0 1 a b : ℝ) * e X.graph 0 2 a c * e X.graph 0 3 a g = 0 := by
  exact_mod_cast star X.rows X.deg (i := 0) (j := 1) (k := 2) (l := 3) (by decide) a b c g

section counts

variable {X}

local notation "s" => (edges X.graph : ℝ)
local notation "k" => (mixed X.graph : ℝ)
local notation "t" => (triangles X.graph : ℝ)
local notation "h" => (paths X.graph : ℝ)
local notation "z" => (squares X.graph : ℝ)
local notation "m" => (opposites X.graph : ℝ)
local notation "ρ" => (X.r : ℝ)

theorem E_eq : X.E = s / 4 + 2 * ρ / 3 := by
  have h1 : s = (links X.graph 0 1 : ℝ) + links X.graph 0 2 + links X.graph 0 3
      + links X.graph 1 2 + links X.graph 1 3 + links X.graph 2 3 := by
    have := edges_eq X.rows
    simp only [← links_eq] at this
    exact_mod_cast this
  rw [Mix.E, wE_eq, xE_mix _ (by decide), xE_mix _ (by decide), xE_mix _ (by decide),
    xE_mix _ (by decide), xE_mix _ (by decide), xE_mix _ (by decide), h1]
  ring

theorem W_eq : X.W = k / 8 + 4 * ρ / 9 := by
  have h1 := mixed_eq X.rows X.deg
  have h2 : k = ((mixed X.graph : ℤ) : ℝ) := by push_cast; rfl
  rw [Mix.W, wW_eq _ (joined_rows _ X.rows), h2, h1]
  repeat rw [xW_mix _ (by decide) (by decide)]
  push_cast; ring

theorem T_eq : X.T = t / 8 + 4 * ρ / 27 := by
  have h1 := triangles_eq X.graph X.rows
  have h2 : t = ((triangles X.graph : ℤ) : ℝ) := by push_cast; rfl
  rw [Mix.T, wT_eq, h2, h1]
  repeat rw [xT_mix _ (by decide) (by decide) (by decide)]
  push_cast; ring

theorem H_eq : X.H = h / 16 + 4 * ρ / 27 := by
  have h1 := paths_eq X.graph
  have h2 : h = ((paths X.graph : ℤ) : ℝ) := by push_cast; rfl
  rw [Mix.H, wH_eq, h2, h1]
  repeat rw [xH_mix _ (by decide)]
  push_cast; ring

theorem Z_eq : X.Z = z / 16 + ρ / 27 := by
  have h1 := squares_eq X.graph
  have h2 : z = ((squares X.graph : ℤ) : ℝ) := by push_cast; rfl
  rw [Mix.Z, wZ_eq, h2, h1]
  repeat rw [xZ_mix _ (by decide)]
  push_cast; ring

theorem L_eq : X.L = ρ / 81 := by
  rw [Mix.L, wL_eq]
  simp only [prod_choice mass (show Distinct 0 1 2 3 by decide), six]
  rw [sum_choice (show Distinct 0 1 2 3 by decide) fun a b c g => mass a * mass b * mass c * mass g *
    (x X.whole 0 1 a b * x X.whole 0 2 a c * x X.whole 0 3 a g * x X.whole 1 2 b c
      * x X.whole 1 3 b g * x X.whole 2 3 c g)]
  simp only [Fintype.sum_sum_type, x_ll, x_lr, x_rl, x_rr _ (show (0 : Fin 4) ≠ 1 by decide),
    x_rr _ (show (0 : Fin 4) ≠ 2 by decide), x_rr _ (show (0 : Fin 4) ≠ 3 by decide),
    x_rr _ (show (1 : Fin 4) ≠ 2 by decide), x_rr _ (show (1 : Fin 4) ≠ 3 by decide),
    x_rr _ (show (2 : Fin 4) ≠ 3 by decide), X.star0, mass, mul_zero, zero_mul, sum_const_zero, add_zero,
    zero_add]
  have key : ∀ a : Fin X.r, ∑ b, ∑ c, ∑ g, (1 / 3 * (1 / 3) * (1 / 3) * (1 / 3) : ℝ) *
      ((if a = b then 1 else 0) * (if a = c then 1 else 0) * (if a = g then 1 else 0)
        * (if b = c then 1 else 0) * (if b = g then 1 else 0) * (if c = g then 1 else 0))
      = 1 / 81 := by
    intro a
    rw [sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp),
      sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp),
      sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    norm_num
  rw [sum_congr rfl fun a _ => key a]
  simp; ring

theorem P_eq : X.P = 6 - s / 2 - 4 * ρ / 3 + (m / 16 + s * ρ / 36 + ρ ^ 2 / 27)
    + (k - t) / 8 + 8 * ρ / 27 - h / 16 - 4 * ρ / 27 + z / 16 + ρ / 27 + ρ / 27 := by
  have h1 : s = (links X.graph 0 1 : ℝ) + links X.graph 0 2 + links X.graph 0 3
      + links X.graph 1 2 + links X.graph 1 3 + links X.graph 2 3 := by
    have := edges_eq X.rows
    simp only [← links_eq] at this
    exact_mod_cast this
  have hM : wM X.whole mass = m / 16 + s * ρ / 36 + ρ ^ 2 / 27 := by
    rw [wM, xE_mix _ (by decide), xE_mix _ (by decide), xE_mix _ (by decide),
      xE_mix _ (by decide), xE_mix _ (by decide), xE_mix _ (by decide), h1, opposites]
    push_cast; ring
  have hF := wF_eq (G := X.whole) mass (joined_rows _ X.rows) X.stars
  rw [row_mass, hM] at hF
  have e1 := E_eq (X := X)
  have e2 := W_eq (X := X)
  have e3 := T_eq (X := X)
  have e4 := H_eq (X := X)
  have e5 := Z_eq (X := X)
  have e6 := L_eq (X := X)
  unfold Mix.E at e1; unfold Mix.W at e2; unfold Mix.T at e3
  unfold Mix.H at e4; unfold Mix.Z at e5; unfold Mix.L at e6
  rw [Mix.P, wP, hF, e1, e2, e3, e4, e5, e6]
  ring

end counts

end Mix

end FourRows

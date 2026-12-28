import FourRows.Remainder
import FourRows.Decide
import Mathlib.Basic.Real.Basic

/-! Weighted counts, and the class mixing a half-unit graph with disjoint four-cliques. -/

namespace FourRows

open Finset

section defs

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph (Fin 4 × α)) [DecidableRel G.Adj] (μ : α → ℝ)

/-- Product mass of independent choices of one label per row, `F` in the text. -/
def wF : ℝ := ∑ f : Fin 4 → α, if ∀ i j, ¬ G.Adj (i, f i) (j, f j) then ∏ i, μ (f i) else 0

/-- Edge mass, `E`. -/
def wE : ℝ := ∑ x : (Fin 4 × α) × (Fin 4 × α),
  if x.1.1 < x.2.1 ∧ G.Adj x.1 x.2 then μ x.1.2 * μ x.2.2 else 0

/-- Wedges using three rows, `W`. The centre comes first. -/
def wW : ℝ := ∑ x : (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α),
  if x.2.1.1 < x.2.2.1 ∧ G.Adj x.1 x.2.1 ∧ G.Adj x.1 x.2.2 then
    μ x.1.2 * μ x.2.1.2 * μ x.2.2.2 else 0

/-- Triangles, `T`. -/
def wT : ℝ := ∑ x : (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α),
  if (x.1.1 < x.2.1.1 ∧ x.2.1.1 < x.2.2.1) ∧ G.Adj x.1 x.2.1 ∧ G.Adj x.1 x.2.2 ∧ G.Adj x.2.1 x.2.2
  then μ x.1.2 * μ x.2.1.2 * μ x.2.2.2 else 0

/-- Unoriented paths with three edges on four rows, `H`. -/
def wH : ℝ := ∑ x : (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α),
  if (Distinct x.1.1 x.2.1.1 x.2.2.1.1 x.2.2.2.1 ∧ x.1.1 < x.2.2.2.1) ∧
    G.Adj x.1 x.2.1 ∧ G.Adj x.2.1 x.2.2.1 ∧ G.Adj x.2.2.1 x.2.2.2 then
    μ x.1.2 * μ x.2.1.2 * μ x.2.2.1.2 * μ x.2.2.2.2 else 0

/-- Unoriented four-cycles on four rows, `Z`. -/
def wZ : ℝ := ∑ x : (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α),
  if (Distinct x.1.1 x.2.1.1 x.2.2.1.1 x.2.2.2.1 ∧ x.1.1 = 0 ∧ x.2.1.1 < x.2.2.2.1) ∧
    G.Adj x.1 x.2.1 ∧ G.Adj x.2.1 x.2.2.1 ∧ G.Adj x.2.2.1 x.2.2.2 ∧ G.Adj x.2.2.2 x.1 then
    μ x.1.2 * μ x.2.1.2 * μ x.2.2.1.2 * μ x.2.2.2.2 else 0

/-- Four-cliques with one vertex per row, `L`. -/
def wL : ℝ := ∑ f : Fin 4 → α, if ∀ i j, i ≠ j → G.Adj (i, f i) (j, f j) then ∏ i, μ (f i) else 0

/-- `P₂ = F - 2 - 2 (4 - E) - (W - T)`. -/
noncomputable def wP : ℝ := wF G μ - 2 - 2 * (4 - wE G μ) - (wW G μ - wT G μ)

/-- Real edge indicator. -/
def x (i j : Fin 4) (a b : α) : ℝ := if G.Adj (i, a) (j, b) then 1 else 0

theorem x_eq (i j : Fin 4) (a b : α) : x G i j a b = (e G i j a b : ℝ) := by
  unfold x e; split_ifs <;> simp

theorem x_symm (i j : Fin 4) (a b : α) : x G i j a b = x G j i b a := by
  simp only [x, G.adj_comm]

def xE (i j : Fin 4) : ℝ := ∑ a, ∑ b, μ a * μ b * x G i j a b
def xW (i j k : Fin 4) : ℝ := ∑ a, ∑ b, ∑ c, μ a * μ b * μ c * (x G i j a b * x G i k a c)
def xT (i j k : Fin 4) : ℝ :=
  ∑ a, ∑ b, ∑ c, μ a * μ b * μ c * (x G i j a b * x G i k a c * x G j k b c)
def xH (i j k l : Fin 4) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ g, μ a * μ b * μ c * μ g * (x G i j a b * x G j k b c * x G k l c g)
def xZ (i j k l : Fin 4) : ℝ := ∑ a, ∑ b, ∑ c, ∑ g,
  μ a * μ b * μ c * μ g * (x G i j a b * x G j k b c * x G k l c g * x G l i g a)

theorem wE_eq : wE G μ = xE G μ 0 1 + xE G μ 0 2 + xE G μ 0 3 + xE G μ 1 2 + xE G μ 1 3
    + xE G μ 2 3 := by
  have h : wE G μ = ∑ i : Fin 4, ∑ j : Fin 4, if i < j then xE G μ i j else 0 := by
    rw [wE, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp only [and_iff_right h, x]; split_ifs <;> simp
    · simp only [h, false_and, ite_false, sum_const_zero]
  rw [h]
  simp [Fin.sum_univ_four]
  ring

/-- Sums over three vertices split into rows and labels. -/
theorem sum_three (F : (Fin 4 × α) → (Fin 4 × α) → (Fin 4 × α) → ℝ) :
    ∑ x : (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α), F x.1 x.2.1 x.2.2
      = ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, F (i, a) (j, b) (k, c) := by
  let φ : (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α) ≃ (Fin 4 × Fin 4 × Fin 4) × (α × α × α) :=
    { toFun := fun x => ((x.1.1, x.2.1.1, x.2.2.1), (x.1.2, x.2.1.2, x.2.2.2))
      invFun := fun y => ((y.1.1, y.2.1), (y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (Fintype.sum_equiv φ _ (fun y => F (y.1.1, y.2.1) (y.1.2.1, y.2.2.1) (y.1.2.2, y.2.2.2))
    (fun _ => rfl)).trans ?_
  simp only [Fintype.sum_prod_type]

theorem wT_eq : wT G μ = xT G μ 0 1 2 + xT G μ 0 1 3 + xT G μ 0 2 3 + xT G μ 1 2 3 := by
  have h : wT G μ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      if i < j ∧ j < k then xT G μ i j k else 0 := by
    rw [wT, sum_three fun u v w => if (u.1 < v.1 ∧ v.1 < w.1) ∧ G.Adj u v ∧ G.Adj u w ∧ G.Adj v w
      then μ u.2 * μ v.2 * μ w.2 else 0]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split_ifs with h
    · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      simp only [and_iff_right h, x]; split_ifs <;> first | (exfalso; tauto) | simp
    · simp only [h, false_and, ite_false, sum_const_zero]
  rw [h]
  simp [Fin.sum_univ_four]

variable {G} in
theorem wW_eq (hr : Rows G) : wW G μ =
    (xW G μ 0 1 2 + xW G μ 0 1 3 + xW G μ 0 2 3) + (xW G μ 1 0 2 + xW G μ 1 0 3 + xW G μ 1 2 3)
    + (xW G μ 2 0 1 + xW G μ 2 0 3 + xW G μ 2 1 3)
    + (xW G μ 3 0 1 + xW G μ 3 0 2 + xW G μ 3 1 2) := by
  have h : wW G μ = ∑ r : Fin 4 × Fin 4 × Fin 4,
      if r.2.1 < r.2.2 ∧ r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 then xW G μ r.1 r.2.1 r.2.2 else 0 := by
    rw [wW, sum_three fun u v w => if v.1 < w.1 ∧ G.Adj u v ∧ G.Adj u w
      then μ u.2 * μ v.2 * μ w.2 else 0]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split_ifs with h
    · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      simp only [and_iff_right h.1, x]; split_ifs <;> first | (exfalso; tauto) | simp
    · refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
      rw [ite_eq_right]
      rintro ⟨h1, h2, h3⟩
      exact h ⟨h1, hr _ _ h2, hr _ _ h3⟩
  rw [h, ← sum_filter, show (univ.filter fun r : Fin 4 × Fin 4 × Fin 4 =>
      r.2.1 < r.2.2 ∧ r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2) =
      {(0,1,2), (0,1,3), (0,2,3), (1,0,2), (1,0,3), (1,2,3), (2,0,1), (2,0,3), (2,1,3),
        (3,0,1), (3,0,2), (3,1,2)} by decide +kernel]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

theorem xH_symm (i j k l : Fin 4) : xH G μ i j k l = xH G μ l k j i := by
  have sw : ∀ F : α → α → α → α → ℝ, ∑ a, ∑ b, ∑ c, ∑ g, F a b c g
      = ∑ g, ∑ c, ∑ b, ∑ a, F a b c g := by
    intro F
    have h1 : Distinct 0 1 2 3 := by decide
    have h2 : Distinct 3 2 1 0 := by decide
    rw [← sum_choice h1 F, ← sum_choice h2 fun g c b a => F a b c g]
  rw [xH, sw]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun g _ => ?_
  rw [x_symm G l k, x_symm G k j, x_symm G j i]
  ring

theorem wH_eq : wH G μ = xH G μ 2 0 1 3 + xH G μ 3 0 1 2 + xH G μ 1 0 2 3 + xH G μ 3 0 2 1
    + xH G μ 1 0 3 2 + xH G μ 2 0 3 1 + xH G μ 0 1 2 3 + xH G μ 3 1 2 0 + xH G μ 0 1 3 2
    + xH G μ 2 1 3 0 + xH G μ 0 2 3 1 + xH G μ 1 2 3 0 := by
  have h : wH G μ = ∑ r : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      if Distinct r.1 r.2.1 r.2.2.1 r.2.2.2 ∧ r.1 < r.2.2.2 then
        xH G μ r.1 r.2.1 r.2.2.1 r.2.2.2 else 0 := by
    rw [wH, sum_vertices fun x u v y => if (Distinct x.1 u.1 v.1 y.1 ∧ x.1 < y.1) ∧
      G.Adj x u ∧ G.Adj u v ∧ G.Adj v y then μ x.2 * μ u.2 * μ v.2 * μ y.2 else 0]
    refine sum_congr rfl fun r _ => ?_
    split_ifs with h
    · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
        sum_congr rfl fun g _ => ?_
      simp only [and_iff_right h, x]; split_ifs <;> first | (exfalso; tauto) | simp
    · simp only [h, false_and, ite_false, sum_const_zero]
  rw [h, ← sum_filter, show (univ.filter fun r : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
      Distinct r.1 r.2.1 r.2.2.1 r.2.2.2 ∧ r.1 < r.2.2.2) =
      {(2,0,1,3), (2,1,0,3), (1,0,2,3), (1,2,0,3), (1,0,3,2), (1,3,0,2), (0,1,2,3), (0,2,1,3),
        (0,1,3,2), (0,3,1,2), (0,2,3,1), (0,3,2,1)} by decide +kernel]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  simp only
  rw [xH_symm G μ 2 1 0 3, xH_symm G μ 1 2 0 3, xH_symm G μ 1 3 0 2, xH_symm G μ 0 2 1 3,
    xH_symm G μ 0 3 1 2, xH_symm G μ 0 3 2 1]
  ring

theorem wZ_eq : wZ G μ = xZ G μ 0 1 2 3 + xZ G μ 0 1 3 2 + xZ G μ 0 2 1 3 := by
  have h : wZ G μ = ∑ r : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      if Distinct r.1 r.2.1 r.2.2.1 r.2.2.2 ∧ r.1 = 0 ∧ r.2.1 < r.2.2.2 then
        xZ G μ r.1 r.2.1 r.2.2.1 r.2.2.2 else 0 := by
    rw [wZ, sum_vertices fun x u v y => if (Distinct x.1 u.1 v.1 y.1 ∧ x.1 = 0 ∧ u.1 < y.1) ∧
      G.Adj x u ∧ G.Adj u v ∧ G.Adj v y ∧ G.Adj y x then μ x.2 * μ u.2 * μ v.2 * μ y.2 else 0]
    refine sum_congr rfl fun r _ => ?_
    split_ifs with h
    · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
        sum_congr rfl fun g _ => ?_
      simp only [and_iff_right h, x]; split_ifs <;> first | (exfalso; tauto) | simp
    · simp only [h, false_and, ite_false, sum_const_zero]
  rw [h, ← sum_filter, show (univ.filter fun r : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
      Distinct r.1 r.2.1 r.2.2.1 r.2.2.2 ∧ r.1 = 0 ∧ r.2.1 < r.2.2.2) =
      {(0,1,2,3), (0,1,3,2), (0,2,1,3)} by decide +kernel]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

end defs

end FourRows

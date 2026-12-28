import FourRows.Defs

/-! Each statistic as a sum over labels, and inclusion-exclusion for independent choices. -/

namespace FourRows

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph (Fin 4 × α)) [DecidableRel G.Adj]

/-- Edge indicator. -/
def e (i j : Fin 4) (a b : α) : ℤ := if G.Adj (i, a) (j, b) then 1 else 0

/-- Degree of `(i, a)` into row `j`. -/
def d (i j : Fin 4) (a : α) : ℤ := ∑ b, e G i j a b

def n (i j : Fin 4) : ℤ := ∑ a, d G i j a
def w (i j k : Fin 4) : ℤ := ∑ a, d G i j a * d G i k a
def T (i j k : Fin 4) : ℤ := ∑ a, ∑ b, ∑ c, e G i j a b * e G i k a c * e G j k b c
def p (x u v y : Fin 4) : ℤ := ∑ b, ∑ c, e G u v b c * d G u x b * d G v y c
def q (i j k l : Fin 4) : ℤ :=
  ∑ a, ∑ b, ∑ c, ∑ g, e G i j a b * e G j k b c * e G k l c g * e G l i g a

theorem e_symm (i j : Fin 4) (a b : α) : e G i j a b = e G j i b a := by
  simp only [e, G.adj_comm]

theorem e01 (i j : Fin 4) (a b : α) : e G i j a b = 0 ∨ e G i j a b = 1 := by
  unfold e; split_ifs <;> simp

theorem e_nonneg (i j : Fin 4) (a b : α) : 0 ≤ e G i j a b := by
  rcases e01 G i j a b with h | h <;> omega

theorem d_nonneg (i j : Fin 4) (a : α) : 0 ≤ d G i j a := sum_nonneg fun _ _ => e_nonneg G ..

theorem e_le_d (i j : Fin 4) (a b : α) : e G i j a b ≤ d G i j a :=
  single_le_sum (f := fun b => e G i j a b) (fun _ _ => e_nonneg G ..) (mem_univ b)

theorem n_symm (i j : Fin 4) : n G i j = n G j i := by
  simp only [n, d]
  rw [sum_comm]
  simp only [e_symm G i j]

theorem p_symm (x u v y : Fin 4) : p G x u v y = p G y v u x := by
  simp only [p]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  rw [e_symm]; ring

/-- `p` counts labelled paths. -/
theorem p_eq (x u v y : Fin 4) : p G x u v y =
    ∑ a, ∑ b, ∑ c, ∑ g, e G x u a b * e G u v b c * e G v y c g := by
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  simp only [d]
  rw [mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [e_symm G u x]; ring

theorem w_eq (i j k : Fin 4) : w G i j k = ∑ a, ∑ b, ∑ c, e G i j a b * e G i k a c := by
  simp only [w, d, sum_mul_sum]

/-- Sums over choices of one label per row, in any order of the rows. -/
theorem sum_choice {R : Type*} [AddCommMonoid R] {i j k l : Fin 4} (h : Distinct i j k l)
    (F : α → α → α → α → R) :
    ∑ f : Fin 4 → α, F (f i) (f j) (f k) (f l) = ∑ a, ∑ b, ∑ c, ∑ g, F a b c g := by
  let φ : (Fin 4 → α) → α × α × α × α := fun f => (f i, f j, f k, f l)
  have hc : ∀ x : Fin 4, x = i ∨ x = j ∨ x = k ∨ x = l := by revert i j k l; decide
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro f g hfg
      simp only [φ, Prod.mk.injEq] at hfg
      funext x
      rcases hc x with rfl | rfl | rfl | rfl <;> tauto
    · simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]; ring
  rw [show ∑ a, ∑ b, ∑ c, ∑ g, F a b c g
      = ∑ x : α × α × α × α, F x.1 x.2.1 x.2.2.1 x.2.2.2 by simp only [Fintype.sum_prod_type]]
  exact Fintype.sum_bijective φ hφ _ _ fun f => rfl

/-- Sums over four vertices split into rows and labels. -/
theorem sum_vertices {R : Type*} [AddCommMonoid R]
    (F : (Fin 4 × α) → (Fin 4 × α) → (Fin 4 × α) → (Fin 4 × α) → R) :
    ∑ x : (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α), F x.1 x.2.1 x.2.2.1 x.2.2.2
      = ∑ r : Fin 4 × Fin 4 × Fin 4 × Fin 4, ∑ a, ∑ b, ∑ c, ∑ g,
          F (r.1, a) (r.2.1, b) (r.2.2.1, c) (r.2.2.2, g) := by
  let φ : (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α) × (Fin 4 × α) ≃
      (Fin 4 × Fin 4 × Fin 4 × Fin 4) × (α × α × α × α) :=
    { toFun := fun x => ((x.1.1, x.2.1.1, x.2.2.1.1, x.2.2.2.1),
        (x.1.2, x.2.1.2, x.2.2.1.2, x.2.2.2.2))
      invFun := fun y => ((y.1.1, y.2.1), (y.1.2.1, y.2.2.1), (y.1.2.2.1, y.2.2.2.1),
        (y.1.2.2.2, y.2.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (Fintype.sum_equiv φ _ (fun y => F (y.1.1, y.2.1) (y.1.2.1, y.2.2.1)
    (y.1.2.2.1, y.2.2.2.1) (y.1.2.2.2, y.2.2.2.2)) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  simp only [Fintype.sum_prod_type]

theorem links_eq (i j : Fin 4) : (links G i j : ℤ) = n G i j := by
  simp only [links, n, d, e, card_filter, Fintype.sum_prod_type]
  push_cast; rfl

theorem paths_eq : (paths G : ℤ) = p G 2 0 1 3 + p G 3 0 1 2 + p G 1 0 2 3 + p G 3 0 2 1
    + p G 1 0 3 2 + p G 2 0 3 1 + p G 0 1 2 3 + p G 3 1 2 0 + p G 0 1 3 2 + p G 2 1 3 0
    + p G 0 2 3 1 + p G 1 2 3 0 := by
  have h : (paths G : ℤ) = ∑ r : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      if Distinct r.1 r.2.1 r.2.2.1 r.2.2.2 ∧ r.1 < r.2.2.2 then p G r.1 r.2.1 r.2.2.1 r.2.2.2
      else 0 := by
    rw [paths, card_filter]
    push_cast
    rw [sum_vertices fun x u v y => if (Distinct x.1 u.1 v.1 y.1 ∧ x.1 < y.1) ∧
      G.Adj x u ∧ G.Adj u v ∧ G.Adj v y then 1 else 0]
    refine sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rw [p_eq]
      simp only [and_iff_right h, e]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
        sum_congr rfl fun g _ => ?_
      split_ifs <;> first | rfl | (exfalso; tauto)
    · simp only [h, false_and, ite_false, sum_const_zero]
  rw [h, ← sum_filter, show (univ.filter fun r : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
      Distinct r.1 r.2.1 r.2.2.1 r.2.2.2 ∧ r.1 < r.2.2.2) =
      {(2,0,1,3), (2,1,0,3), (1,0,2,3), (1,2,0,3), (1,0,3,2), (1,3,0,2), (0,1,2,3), (0,2,1,3),
        (0,1,3,2), (0,3,1,2), (0,2,3,1), (0,3,2,1)} by decide +kernel]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  simp only
  rw [p_symm G 2 1 0 3, p_symm G 1 2 0 3, p_symm G 1 3 0 2, p_symm G 0 2 1 3, p_symm G 0 3 1 2,
    p_symm G 0 3 2 1]
  ring

theorem squares_eq : (squares G : ℤ) = q G 0 1 2 3 + q G 0 1 3 2 + q G 0 2 1 3 := by
  have h : (squares G : ℤ) = ∑ r : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      if Distinct r.1 r.2.1 r.2.2.1 r.2.2.2 ∧ r.1 = 0 ∧ r.2.1 < r.2.2.2 then
        q G r.1 r.2.1 r.2.2.1 r.2.2.2 else 0 := by
    rw [squares, card_filter]
    push_cast
    rw [sum_vertices fun x u v y => if (Distinct x.1 u.1 v.1 y.1 ∧ x.1 = 0 ∧ u.1 < y.1) ∧
      G.Adj x u ∧ G.Adj u v ∧ G.Adj v y ∧ G.Adj y x then 1 else 0]
    refine sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rw [q]
      simp only [and_iff_right h, e]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
        sum_congr rfl fun g _ => ?_
      split_ifs <;> first | rfl | (exfalso; tauto)
    · simp only [h, false_and, ite_false, sum_const_zero]
  rw [h, ← sum_filter, show (univ.filter fun r : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
      Distinct r.1 r.2.1 r.2.2.1 r.2.2.2 ∧ r.1 = 0 ∧ r.2.1 < r.2.2.2) =
      {(0,1,2,3), (0,1,3,2), (0,2,1,3)} by decide +kernel]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

end FourRows

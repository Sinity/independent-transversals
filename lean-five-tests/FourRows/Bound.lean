import FourRows.Choices
import FourRows.Link

/-! Marks at edge endpoints and the bound `2t + z ≤ P`. -/

namespace FourRows

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph (Fin 4 × α)) [DecidableRel G.Adj]

/-- Endpoints in row `i` whose link-degree towards row `j` is one. -/
def M (i j : Fin 4) : ℤ := ∑ a, if d G i j a = 1 then 1 else 0

/-- Edges between rows `i` and `j` marked at both ends. -/
def D (i j : Fin 4) : ℕ := #{x : α × α | G.Adj (i, x.1) (j, x.2) ∧ d G i j x.1 = 1 ∧ d G j i x.2 = 1}

/-- Paths and triangles whose distinguished edge lies between rows `i` and `j`. -/
def X (i j k l : Fin 4) : ℤ := p G k i j l + p G l i j k + T G i j k + T G i j l

theorem D_eq (i j : Fin 4) : (D G i j : ℤ) = ∑ a, ∑ b, e G i j a b *
    ((if d G i j a = 1 then 1 else 0) * (if d G j i b = 1 then 1 else 0)) := by
  rw [D, card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [e]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem T_nonneg (i j k : Fin 4) : 0 ≤ T G i j k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (e_nonneg G ..) (e_nonneg G ..)) (e_nonneg G ..)

theorem p_nonneg (x u v y : Fin 4) : 0 ≤ p G x u v y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (e_nonneg G ..) (d_nonneg G ..)) (d_nonneg G ..)

theorem T_swap (i j k : Fin 4) : T G i j k = T G i k j := by
  simp only [T]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  rw [e_symm G j k]; ring

theorem T_flip (i j k : Fin 4) : T G i j k = T G j i k := by
  simp only [T]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [e_symm G i j]; ring

/-- A common neighbour needs a neighbour on each side. -/
theorem T_le (i j k : Fin 4) :
    T G i j k ≤ ∑ a, ∑ b, e G i j a b * (d G i k a * d G j k b) := by
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  calc ∑ c, e G i j a b * e G i k a c * e G j k b c
      ≤ ∑ c, e G i j a b * (e G i k a c * d G j k b) := by
        refine sum_le_sum fun c _ => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (e_le_d G ..) (e_nonneg G ..)) (e_nonneg G ..)
    _ = _ := by rw [← mul_sum, ← sum_mul]; rfl

theorem X_le (i j k l : Fin 4) : X G i j k l ≤ ∑ a, ∑ b, e G i j a b *
    ((d G i k a + d G i l a) * (d G j k b + d G j l b)) := by
  have h1 := T_le G i j k
  have h2 := T_le G i j l
  calc X G i j k l ≤ p G k i j l + p G l i j k
        + ∑ a, ∑ b, e G i j a b * (d G i k a * d G j k b)
        + ∑ a, ∑ b, e G i j a b * (d G i l a * d G j l b) := by unfold X; linarith
    _ = _ := by
        simp only [p, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

section local_bounds

variable {G} (hr : Rows G) (hd : ∀ v, G.degree v ≤ 2) {i j k l : Fin 4} (h : Distinct i j k l)
include hr hd h

/-- Distinguished edges are marked at both ends. -/
theorem X_le_D : X G i j k l ≤ D G i j := by
  rw [D_eq]
  refine (X_le G i j k l).trans (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_)
  have h1 := deg_le hr hd h a
  have h2 := deg_le hr hd (i := j) (j := i) (k := k) (l := l)
    (by obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; exact ⟨h1.symm, h4, h5, h2, h3, h6⟩) b
  have h3 := e_le_d G i j a b
  have h4 := e_le_d G j i b a
  rw [e_symm] at h4
  have q1 := d_nonneg G i k a
  have q2 := d_nonneg G i l a
  have q3 := d_nonneg G j k b
  have q4 := d_nonneg G j l b
  rcases e01 G i j a b with u | u
  · rw [u]; simp
  rw [u] at h3 h4 ⊢
  obtain ⟨x, hx⟩ : ∃ x, x = d G i k a + d G i l a := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = d G j k b + d G j l b := ⟨_, rfl⟩
  rw [← hx, ← hy]
  have x0 : 0 ≤ x := by omega
  have x1 : x ≤ 1 := by omega
  have y0 : 0 ≤ y := by omega
  have y1 : y ≤ 1 := by omega
  interval_cases x
  · simp only [zero_mul, mul_zero]; split_ifs <;> simp
  interval_cases y
  · simp only [mul_zero]; split_ifs <;> simp
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- Each distinguished edge uses a mixed vertex at both ends. -/
theorem X_le_w : 2 * X G i j k l ≤ w G i j k + w G i j l + w G j i k + w G j i l := by
  have e1 : w G i j k + w G i j l = ∑ a, ∑ b, e G i j a b * (d G i k a + d G i l a) := by
    simp only [w, ← sum_add_distrib, ← sum_mul]
    exact sum_congr rfl fun a _ => by rw [← mul_add]; rfl
  have e2 : w G j i k + w G j i l = ∑ a, ∑ b, e G i j a b * (d G j k b + d G j l b) := by
    rw [sum_comm]
    simp only [w, ← sum_add_distrib, ← sum_mul]
    refine sum_congr rfl fun b _ => ?_
    simp only [e_symm G i j]
    rw [← mul_add]; rfl
  have := X_le G i j k l
  rw [add_assoc, e1, e2, ← sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have h1 := deg_le hr hd h a
  have h2 := deg_le hr hd (i := j) (j := i) (k := k) (l := l)
    (by obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; exact ⟨h1.symm, h4, h5, h2, h3, h6⟩) b
  have h3 := e_le_d G i j a b
  have h4 := e_le_d G j i b a
  rw [e_symm] at h4
  have q1 := d_nonneg G i k a
  have q2 := d_nonneg G i l a
  have q3 := d_nonneg G j k b
  have q4 := d_nonneg G j l b
  rcases e01 G i j a b with u | u
  · rw [u]; simp
  rw [u] at h3 h4 ⊢
  nlinarith

/-- Marks at the vertices of one row. -/
theorem marks_le : M G i j + M G i k + M G i l + (n G i j + n G i k + n G i l)
    ≤ 2 * (w G i j k + w G i j l + w G i k l) + 2 * Fintype.card α := by
  have hc : (2 * Fintype.card α : ℤ) = ∑ _a : α, 2 := by simp [mul_comm]
  rw [hc]
  simp only [M, n, w, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h1 := deg_le hr hd h a
  have q1 := d_nonneg G i j a
  have q2 := d_nonneg G i k a
  have q3 := d_nonneg G i l a
  generalize d G i j a = x at *
  generalize d G i k a = y at *
  generalize d G i l a = z at *
  have hx : x ≤ 2 := by omega
  have hy : y ≤ 2 := by omega
  have hz : z ≤ 2 := by omega
  interval_cases x <;> interval_cases y <;> interval_cases z <;> first | omega | simp

/-- One link, after deleting `t` doubly marked edges. -/
theorem link_le (t : ℕ) (ht : t ≤ D G i j) :
    (f (links G i j - t) : ℤ) + t + D G i j ≤ M G i j + M G j i := by
  have key : ∀ {i j k l : Fin 4}, Distinct i j k l → ∀ a b, G.Adj (i, a) (j, b) →
      ¬ d G i j a = 1 → ∃ b' ≠ b, G.Adj (i, a) (j, b') := by
    intro i j k l h a b hab hn
    by_contra hc
    push Not at hc
    apply hn
    rw [d, sum_eq_single b (fun b' _ hb => by simp [e, hc b' hb]) (by simp)]
    simp [e, hab]
  have h' : Distinct j i k l := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; exact ⟨h1.symm, h4, h5, h2, h3, h6⟩
  have L := link (fun a b => G.Adj (i, a) (j, b)) (fun a => d G i j a = 1)
    (fun b => d G j i b = 1) (key h)
    (fun a b hab hn => by
      obtain ⟨a', h1, h2⟩ := key h' b a hab.symm hn
      exact ⟨a', h1, h2.symm⟩) t ht
  change t + _ + f (links G i j - t) ≤ links G i j at L
  have U : ((#{x : α × α | G.Adj (i, x.1) (j, x.2) ∧ ¬ d G i j x.1 = 1 ∧ ¬ d G j i x.2 = 1} : ℕ)
      : ℤ) = links G i j - M G i j - M G j i + D G i j := by
    have m1 : M G i j = ∑ a, ∑ b, e G i j a b * (if d G i j a = 1 then 1 else 0) := by
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_mul]
      change _ = d G i j a * _
      split_ifs with h
      · rw [h]; rfl
      · simp
    have m2 : M G j i = ∑ a, ∑ b, e G i j a b * (if d G j i b = 1 then 1 else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_mul]
      simp only [e_symm G i j]
      change _ = d G j i b * _
      split_ifs with h
      · rw [h]; rfl
      · simp
    rw [m1, m2, D_eq, links_eq, n, card_filter]
    push_cast
    simp only [d.eq_1 G i j, Fintype.sum_prod_type]
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [← d.eq_1 G i j]
    unfold e
    split_ifs <;> first | (exfalso; tauto) | norm_num
  zify at L
  linarith

/-- The edges at one row. -/
theorem row_le : n G i j + n G i k + n G i l ≤ 2 * Fintype.card α := by
  have hc : (2 * Fintype.card α : ℤ) = ∑ _a : α, 2 := by simp [mul_comm]
  rw [hc]
  simp only [n, ← sum_add_distrib]
  exact sum_le_sum fun a _ => deg_le hr hd h a

end local_bounds

end FourRows

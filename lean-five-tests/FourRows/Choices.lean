import FourRows.Identity

/-! Inclusion-exclusion over the edges selected by a choice of one label per row. -/

namespace FourRows

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph (Fin 4 × α)) [DecidableRel G.Adj]

section sums

variable {i j k l : Fin 4} (h : Distinct i j k l)
include h

theorem s_edge : ∑ f : Fin 4 → α, e G i j (f i) (f j) = (Fintype.card α : ℤ) ^ 2 * n G i j := by
  rw [sum_choice h fun a b _ _ => e G i j a b]
  simp only [sum_const, card_univ, nsmul_eq_mul, n, d, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem s_wedge : ∑ f : Fin 4 → α, e G i j (f i) (f j) * e G i k (f i) (f k)
    = (Fintype.card α : ℤ) * w G i j k := by
  rw [sum_choice h fun a b c _ => e G i j a b * e G i k a c]
  simp only [sum_const, card_univ, nsmul_eq_mul, w_eq, mul_sum]

theorem s_match : ∑ f : Fin 4 → α, e G i j (f i) (f j) * e G k l (f k) (f l)
    = n G i j * n G k l := by
  rw [sum_choice h fun a b c g => e G i j a b * e G k l c g]
  simp only [n, d]
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]

theorem s_tri : ∑ f : Fin 4 → α, e G i j (f i) (f j) * e G i k (f i) (f k) * e G j k (f j) (f k)
    = (Fintype.card α : ℤ) * T G i j k := by
  rw [sum_choice h fun a b c _ => e G i j a b * e G i k a c * e G j k b c]
  simp only [sum_const, card_univ, nsmul_eq_mul, T, mul_sum]

theorem s_path : ∑ f : Fin 4 → α, e G i j (f i) (f j) * e G j k (f j) (f k) * e G k l (f k) (f l)
    = p G i j k l := by
  rw [sum_choice h fun a b c g => e G i j a b * e G j k b c * e G k l c g, p_eq]

theorem s_square : ∑ f : Fin 4 → α,
    e G i j (f i) (f j) * e G j k (f j) (f k) * e G k l (f k) (f l) * e G l i (f l) (f i)
    = q G i j k l := by
  rw [sum_choice h fun a b c g => e G i j a b * e G j k b c * e G k l c g * e G l i g a, q]

end sums

/-- All edge sets on four points without a vertex of degree three. -/
theorem point {a b c x y z : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (s0 : a * b * c = 0) (s1 : a * x * y = 0) (s2 : b * x * z = 0) (s3 : c * y * z = 0) :
    (1 - a) * (1 - b) * (1 - c) * (1 - x) * (1 - y) * (1 - z) =
      1 - (a + b + c + x + y + z)
      + (a * b + a * c + b * c + a * x + a * y + x * y + b * x + b * z + x * z
          + c * y + c * z + y * z)
      + (a * z + b * y + c * x)
      - (a * b * x + a * c * y + b * c * z + x * y * z)
      - (b * a * y + c * a * x + a * b * z + c * b * x + a * c * z + b * c * y
          + a * x * z + y * x * b + a * y * z + x * y * c + b * z * y + x * z * c)
      + (a * x * z * c + a * y * z * b + b * x * y * c) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first
      | rfl
      | exact absurd s0 (by decide)
      | exact absurd s1 (by decide)
      | exact absurd s2 (by decide)
      | exact absurd s3 (by decide)

variable {G} in
theorem star (hr : Rows G) (hd : ∀ v, G.degree v ≤ 2) {i j k l : Fin 4} (h : Distinct i j k l)
    (a b c g : α) : e G i j a b * e G i k a c * e G i l a g = 0 := by
  have hs := deg_le hr hd h a
  have h1 := e_le_d G i j a b
  have h2 := e_le_d G i k a c
  have h3 := e_le_d G i l a g
  rcases e01 G i j a b with u | u <;> rcases e01 G i k a c with v | v <;>
    rcases e01 G i l a g with t | t <;> rw [u, v, t] <;> first | rfl | omega

theorem indicator (hr : Rows G) (f : Fin 4 → α) :
    (if ∀ i j, ¬ G.Adj (i, f i) (j, f j) then (1 : ℤ) else 0) =
      (1 - e G 0 1 (f 0) (f 1)) * (1 - e G 0 2 (f 0) (f 2)) * (1 - e G 0 3 (f 0) (f 3))
      * (1 - e G 1 2 (f 1) (f 2)) * (1 - e G 1 3 (f 1) (f 3)) * (1 - e G 2 3 (f 2) (f 3)) := by
  split_ifs with h
  · simp [e, h]
  · push Not at h
    obtain ⟨i, j, hij⟩ := h
    have h1 : e G i j (f i) (f j) = 1 := by simp [e, hij]
    have h2 : e G j i (f j) (f i) = 1 := by simp [e, hij.symm]
    have hne := hr _ _ hij
    simp only at hne
    clear hij
    symm
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hne
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 h2
    all_goals simp [h1, h2]

/-- Inclusion-exclusion for rows of any finite size. The hypotheses are that edges join different
rows and that every degree is at most two. -/
theorem choices_eq (hr : Rows G) (hd : ∀ v, G.degree v ≤ 2) :
    (choices G : ℤ) = (Fintype.card α : ℤ) ^ 4 - (Fintype.card α : ℤ) ^ 2 * edges G
      + Fintype.card α * (mixed G - triangles G) + opposites G - paths G + squares G := by
  have h : (choices G : ℤ) = ∑ f : Fin 4 → α,
      (1 - (e G 0 1 (f 0) (f 1) + e G 0 2 (f 0) (f 2) + e G 0 3 (f 0) (f 3)
        + e G 1 2 (f 1) (f 2) + e G 1 3 (f 1) (f 3) + e G 2 3 (f 2) (f 3))
      + (e G 0 1 (f 0) (f 1) * e G 0 2 (f 0) (f 2) + e G 0 1 (f 0) (f 1) * e G 0 3 (f 0) (f 3)
        + e G 0 2 (f 0) (f 2) * e G 0 3 (f 0) (f 3)
        + e G 1 0 (f 1) (f 0) * e G 1 2 (f 1) (f 2) + e G 1 0 (f 1) (f 0) * e G 1 3 (f 1) (f 3)
        + e G 1 2 (f 1) (f 2) * e G 1 3 (f 1) (f 3)
        + e G 2 0 (f 2) (f 0) * e G 2 1 (f 2) (f 1) + e G 2 0 (f 2) (f 0) * e G 2 3 (f 2) (f 3)
        + e G 2 1 (f 2) (f 1) * e G 2 3 (f 2) (f 3)
        + e G 3 0 (f 3) (f 0) * e G 3 1 (f 3) (f 1) + e G 3 0 (f 3) (f 0) * e G 3 2 (f 3) (f 2)
        + e G 3 1 (f 3) (f 1) * e G 3 2 (f 3) (f 2))
      + (e G 0 1 (f 0) (f 1) * e G 2 3 (f 2) (f 3) + e G 0 2 (f 0) (f 2) * e G 1 3 (f 1) (f 3)
        + e G 0 3 (f 0) (f 3) * e G 1 2 (f 1) (f 2))
      - (e G 0 1 (f 0) (f 1) * e G 0 2 (f 0) (f 2) * e G 1 2 (f 1) (f 2)
        + e G 0 1 (f 0) (f 1) * e G 0 3 (f 0) (f 3) * e G 1 3 (f 1) (f 3)
        + e G 0 2 (f 0) (f 2) * e G 0 3 (f 0) (f 3) * e G 2 3 (f 2) (f 3)
        + e G 1 2 (f 1) (f 2) * e G 1 3 (f 1) (f 3) * e G 2 3 (f 2) (f 3))
      - (e G 2 0 (f 2) (f 0) * e G 0 1 (f 0) (f 1) * e G 1 3 (f 1) (f 3)
        + e G 3 0 (f 3) (f 0) * e G 0 1 (f 0) (f 1) * e G 1 2 (f 1) (f 2)
        + e G 1 0 (f 1) (f 0) * e G 0 2 (f 0) (f 2) * e G 2 3 (f 2) (f 3)
        + e G 3 0 (f 3) (f 0) * e G 0 2 (f 0) (f 2) * e G 2 1 (f 2) (f 1)
        + e G 1 0 (f 1) (f 0) * e G 0 3 (f 0) (f 3) * e G 3 2 (f 3) (f 2)
        + e G 2 0 (f 2) (f 0) * e G 0 3 (f 0) (f 3) * e G 3 1 (f 3) (f 1)
        + e G 0 1 (f 0) (f 1) * e G 1 2 (f 1) (f 2) * e G 2 3 (f 2) (f 3)
        + e G 3 1 (f 3) (f 1) * e G 1 2 (f 1) (f 2) * e G 2 0 (f 2) (f 0)
        + e G 0 1 (f 0) (f 1) * e G 1 3 (f 1) (f 3) * e G 3 2 (f 3) (f 2)
        + e G 2 1 (f 2) (f 1) * e G 1 3 (f 1) (f 3) * e G 3 0 (f 3) (f 0)
        + e G 0 2 (f 0) (f 2) * e G 2 3 (f 2) (f 3) * e G 3 1 (f 3) (f 1)
        + e G 1 2 (f 1) (f 2) * e G 2 3 (f 2) (f 3) * e G 3 0 (f 3) (f 0))
      + (e G 0 1 (f 0) (f 1) * e G 1 2 (f 1) (f 2) * e G 2 3 (f 2) (f 3) * e G 3 0 (f 3) (f 0)
        + e G 0 1 (f 0) (f 1) * e G 1 3 (f 1) (f 3) * e G 3 2 (f 3) (f 2) * e G 2 0 (f 2) (f 0)
        + e G 0 2 (f 0) (f 2) * e G 2 1 (f 2) (f 1) * e G 1 3 (f 1) (f 3)
          * e G 3 0 (f 3) (f 0))) := by
    rw [choices, card_filter]
    push_cast
    refine sum_congr rfl fun f _ => ?_
    rw [indicator G hr f]
    have s0 := star hr hd (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (f 0) (f 1) (f 2) (f 3)
    have s1 := star hr hd (i := 1) (j := 0) (k := 2) (l := 3) (by decide) (f 1) (f 0) (f 2) (f 3)
    have s2 := star hr hd (i := 2) (j := 0) (k := 1) (l := 3) (by decide) (f 2) (f 0) (f 1) (f 3)
    have s3 := star hr hd (i := 3) (j := 0) (k := 1) (l := 2) (by decide) (f 3) (f 0) (f 1) (f 2)
    rw [e_symm G 1 0] at s1 ⊢
    rw [e_symm G 2 0, e_symm G 2 1] at s2 ⊢
    rw [e_symm G 3 0, e_symm G 3 1, e_symm G 3 2] at s3 ⊢
    exact point (e01 ..) (e01 ..) (e01 ..) (e01 ..) (e01 ..) (e01 ..) s0 s1 s2 s3
  rw [h]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [s_edge G (i := 0) (j := 1) (k := 2) (l := 3) (by decide),
    s_edge G (i := 0) (j := 2) (k := 1) (l := 3) (by decide),
    s_edge G (i := 0) (j := 3) (k := 1) (l := 2) (by decide),
    s_edge G (i := 1) (j := 2) (k := 0) (l := 3) (by decide),
    s_edge G (i := 1) (j := 3) (k := 0) (l := 2) (by decide),
    s_edge G (i := 2) (j := 3) (k := 0) (l := 1) (by decide),
    s_wedge G (i := 0) (j := 1) (k := 2) (l := 3) (by decide),
    s_wedge G (i := 0) (j := 1) (k := 3) (l := 2) (by decide),
    s_wedge G (i := 0) (j := 2) (k := 3) (l := 1) (by decide),
    s_wedge G (i := 1) (j := 0) (k := 2) (l := 3) (by decide),
    s_wedge G (i := 1) (j := 0) (k := 3) (l := 2) (by decide),
    s_wedge G (i := 1) (j := 2) (k := 3) (l := 0) (by decide),
    s_wedge G (i := 2) (j := 0) (k := 1) (l := 3) (by decide),
    s_wedge G (i := 2) (j := 0) (k := 3) (l := 1) (by decide),
    s_wedge G (i := 2) (j := 1) (k := 3) (l := 0) (by decide),
    s_wedge G (i := 3) (j := 0) (k := 1) (l := 2) (by decide),
    s_wedge G (i := 3) (j := 0) (k := 2) (l := 1) (by decide),
    s_wedge G (i := 3) (j := 1) (k := 2) (l := 0) (by decide),
    s_match G (i := 0) (j := 1) (k := 2) (l := 3) (by decide),
    s_match G (i := 0) (j := 2) (k := 1) (l := 3) (by decide),
    s_match G (i := 0) (j := 3) (k := 1) (l := 2) (by decide),
    s_tri G (i := 0) (j := 1) (k := 2) (l := 3) (by decide),
    s_tri G (i := 0) (j := 1) (k := 3) (l := 2) (by decide),
    s_tri G (i := 0) (j := 2) (k := 3) (l := 1) (by decide),
    s_tri G (i := 1) (j := 2) (k := 3) (l := 0) (by decide)]
  rw [s_path G (i := 2) (j := 0) (k := 1) (l := 3) (by decide),
    s_path G (i := 3) (j := 0) (k := 1) (l := 2) (by decide),
    s_path G (i := 1) (j := 0) (k := 2) (l := 3) (by decide),
    s_path G (i := 3) (j := 0) (k := 2) (l := 1) (by decide),
    s_path G (i := 1) (j := 0) (k := 3) (l := 2) (by decide),
    s_path G (i := 2) (j := 0) (k := 3) (l := 1) (by decide),
    s_path G (i := 0) (j := 1) (k := 2) (l := 3) (by decide),
    s_path G (i := 3) (j := 1) (k := 2) (l := 0) (by decide),
    s_path G (i := 0) (j := 1) (k := 3) (l := 2) (by decide),
    s_path G (i := 2) (j := 1) (k := 3) (l := 0) (by decide),
    s_path G (i := 0) (j := 2) (k := 3) (l := 1) (by decide),
    s_path G (i := 1) (j := 2) (k := 3) (l := 0) (by decide),
    s_square G (i := 0) (j := 1) (k := 2) (l := 3) (by decide),
    s_square G (i := 0) (j := 1) (k := 3) (l := 2) (by decide),
    s_square G (i := 0) (j := 2) (k := 1) (l := 3) (by decide)]
  rw [edges_eq hr, mixed_eq hr hd, triangles_eq G hr, paths_eq, squares_eq, opposites]
  push_cast
  simp only [links_eq, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end FourRows

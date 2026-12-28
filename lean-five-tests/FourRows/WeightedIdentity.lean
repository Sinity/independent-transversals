import FourRows.Weighted

/-! Weighted inclusion-exclusion when every star selected by a choice lies in a four-clique. -/

namespace FourRows

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph (Fin 4 × α)) [DecidableRel G.Adj] (μ : α → ℝ)

/-- Every choice either selects no vertex joined to the three others, or selects a four-clique. -/
def Stars : Prop := ∀ f : Fin 4 → α,
  (e G 0 1 (f 0) (f 1) * e G 0 2 (f 0) (f 2) * e G 0 3 (f 0) (f 3) = 0 ∧
    e G 0 1 (f 0) (f 1) * e G 1 2 (f 1) (f 2) * e G 1 3 (f 1) (f 3) = 0 ∧
    e G 0 2 (f 0) (f 2) * e G 1 2 (f 1) (f 2) * e G 2 3 (f 2) (f 3) = 0 ∧
    e G 0 3 (f 0) (f 3) * e G 1 3 (f 1) (f 3) * e G 2 3 (f 2) (f 3) = 0) ∨
  (e G 0 1 (f 0) (f 1) = 1 ∧ e G 0 2 (f 0) (f 2) = 1 ∧ e G 0 3 (f 0) (f 3) = 1 ∧
    e G 1 2 (f 1) (f 2) = 1 ∧ e G 1 3 (f 1) (f 3) = 1 ∧ e G 2 3 (f 2) (f 3) = 1)

theorem point4 {a b c x y z : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (h : (a * b * c = 0 ∧ a * x * y = 0 ∧ b * x * z = 0 ∧ c * y * z = 0) ∨
      (a = 1 ∧ b = 1 ∧ c = 1 ∧ x = 1 ∧ y = 1 ∧ z = 1)) :
    (1 - a) * (1 - b) * (1 - c) * (1 - x) * (1 - y) * (1 - z) =
      1 - (a + b + c + x + y + z)
      + (a * b + a * c + b * c + a * x + a * y + x * y + b * x + b * z + x * z
          + c * y + c * z + y * z)
      + (a * z + b * y + c * x)
      - (a * b * x + a * c * y + b * c * z + x * y * z)
      - (b * a * y + c * a * x + a * b * z + c * b * x + a * c * z + b * c * y
          + a * x * z + y * x * b + a * y * z + x * y * c + b * z * y + x * z * c)
      + (a * x * z * c + a * y * z * b + b * x * y * c)
      + 3 * (a * b * c * x * y * z) := by
  rcases h with ⟨s0, s1, s2, s3⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [s0, point ha hb hc hx hy hz s0 s1 s2 s3]; ring
  · norm_num

theorem prod_choice : ∀ {i j k l : Fin 4}, Distinct i j k l → ∀ f : Fin 4 → α,
    ∏ v, μ (f v) = μ (f i) * μ (f j) * μ (f k) * μ (f l) := by
  intro i j k l h f
  have := univ_eq h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [this, prod_insert (by simp [*]), prod_insert (by simp [*]), prod_insert (by simp [*]),
    prod_singleton]
  ring

section sums

variable {i j k l : Fin 4} (h : Distinct i j k l)
include h

theorem r_edge : ∑ f : Fin 4 → α, (∏ v, μ (f v)) * x G i j (f i) (f j)
    = (∑ a, μ a) ^ 2 * xE G μ i j := by
  simp only [prod_choice μ h]
  rw [sum_choice h fun a b c g => μ a * μ b * μ c * μ g * x G i j a b, xE, sq, sum_mul_sum,
    mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun g _ => by ring

theorem r_wedge : ∑ f : Fin 4 → α, (∏ v, μ (f v)) * (x G i j (f i) (f j) * x G i k (f i) (f k))
    = (∑ a, μ a) * xW G μ i j k := by
  simp only [prod_choice μ h]
  rw [sum_choice h fun a b c g => μ a * μ b * μ c * μ g * (x G i j a b * x G i k a c), xW, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun g _ => by ring

theorem r_match : ∑ f : Fin 4 → α, (∏ v, μ (f v)) * (x G i j (f i) (f j) * x G k l (f k) (f l))
    = xE G μ i j * xE G μ k l := by
  simp only [prod_choice μ h]
  rw [sum_choice h fun a b c g => μ a * μ b * μ c * μ g * (x G i j a b * x G k l c g), xE, xE,
    sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun g _ => by ring

theorem r_tri : ∑ f : Fin 4 → α, (∏ v, μ (f v)) *
      (x G i j (f i) (f j) * x G i k (f i) (f k) * x G j k (f j) (f k))
    = (∑ a, μ a) * xT G μ i j k := by
  simp only [prod_choice μ h]
  rw [sum_choice h fun a b c g => μ a * μ b * μ c * μ g * (x G i j a b * x G i k a c * x G j k b c),
    xT, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun g _ => by ring

theorem r_path : ∑ f : Fin 4 → α, (∏ v, μ (f v)) *
      (x G i j (f i) (f j) * x G j k (f j) (f k) * x G k l (f k) (f l)) = xH G μ i j k l := by
  simp only [prod_choice μ h]
  exact sum_choice h fun a b c g =>
    μ a * μ b * μ c * μ g * (x G i j a b * x G j k b c * x G k l c g)

theorem r_square : ∑ f : Fin 4 → α, (∏ v, μ (f v)) * (x G i j (f i) (f j) * x G j k (f j) (f k)
      * x G k l (f k) (f l) * x G l i (f l) (f i)) = xZ G μ i j k l := by
  simp only [prod_choice μ h]
  exact sum_choice h fun a b c g =>
    μ a * μ b * μ c * μ g * (x G i j a b * x G j k b c * x G k l c g * x G l i g a)

end sums

/-- The six edges selected by a choice. -/
def six (f : Fin 4 → α) : ℝ := x G 0 1 (f 0) (f 1) * x G 0 2 (f 0) (f 2) * x G 0 3 (f 0) (f 3)
  * x G 1 2 (f 1) (f 2) * x G 1 3 (f 1) (f 3) * x G 2 3 (f 2) (f 3)

theorem wL_eq : wL G μ = ∑ f : Fin 4 → α, (∏ v, μ (f v)) * six G f := by
  rw [wL]
  refine sum_congr rfl fun f _ => ?_
  have key : (∀ i j, i ≠ j → G.Adj (i, f i) (j, f j)) ↔
      G.Adj (0, f 0) (1, f 1) ∧ G.Adj (0, f 0) (2, f 2) ∧ G.Adj (0, f 0) (3, f 3) ∧
      G.Adj (1, f 1) (2, f 2) ∧ G.Adj (1, f 1) (3, f 3) ∧ G.Adj (2, f 2) (3, f 3) := by
    constructor
    · intro h
      exact ⟨h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide),
        h _ _ (by decide), h _ _ (by decide)⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩ i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | assumption | (apply G.adj_symm; assumption)
  rw [if_congr key rfl rfl]
  by_cases h1 : G.Adj (0, f 0) (1, f 1)
  swap; · simp [six, x, h1]
  by_cases h2 : G.Adj (0, f 0) (2, f 2)
  swap; · simp [six, x, h2]
  by_cases h3 : G.Adj (0, f 0) (3, f 3)
  swap; · simp [six, x, h3]
  by_cases h4 : G.Adj (1, f 1) (2, f 2)
  swap; · simp [six, x, h4]
  by_cases h5 : G.Adj (1, f 1) (3, f 3)
  swap; · simp [six, x, h5]
  by_cases h6 : G.Adj (2, f 2) (3, f 3)
  swap; · simp [six, x, h6]
  simp [six, x, h1, h2, h3, h4, h5, h6]

/-- The product `M` of opposite edge masses, summed over the three pairs. -/
def wM : ℝ := xE G μ 0 1 * xE G μ 2 3 + xE G μ 0 2 * xE G μ 1 3 + xE G μ 0 3 * xE G μ 1 2

variable {G} in
/-- Weighted inclusion-exclusion. -/
theorem wF_eq (hr : Rows G) (hs : Stars G) : wF G μ = (∑ a, μ a) ^ 4 - (∑ a, μ a) ^ 2 * wE G μ
    + (∑ a, μ a) * (wW G μ - wT G μ) + wM G μ - wH G μ + wZ G μ + 3 * wL G μ := by
  have h : wF G μ = ∑ f : Fin 4 → α, ((∏ v, μ (f v))
      - ((∏ v, μ (f v)) * x G 0 1 (f 0) (f 1) + (∏ v, μ (f v)) * x G 0 2 (f 0) (f 2)
        + (∏ v, μ (f v)) * x G 0 3 (f 0) (f 3) + (∏ v, μ (f v)) * x G 1 2 (f 1) (f 2)
        + (∏ v, μ (f v)) * x G 1 3 (f 1) (f 3) + (∏ v, μ (f v)) * x G 2 3 (f 2) (f 3))
      + ((∏ v, μ (f v)) * (x G 0 1 (f 0) (f 1) * x G 0 2 (f 0) (f 2))
        + (∏ v, μ (f v)) * (x G 0 1 (f 0) (f 1) * x G 0 3 (f 0) (f 3))
        + (∏ v, μ (f v)) * (x G 0 2 (f 0) (f 2) * x G 0 3 (f 0) (f 3))
        + (∏ v, μ (f v)) * (x G 1 0 (f 1) (f 0) * x G 1 2 (f 1) (f 2))
        + (∏ v, μ (f v)) * (x G 1 0 (f 1) (f 0) * x G 1 3 (f 1) (f 3))
        + (∏ v, μ (f v)) * (x G 1 2 (f 1) (f 2) * x G 1 3 (f 1) (f 3))
        + (∏ v, μ (f v)) * (x G 2 0 (f 2) (f 0) * x G 2 1 (f 2) (f 1))
        + (∏ v, μ (f v)) * (x G 2 0 (f 2) (f 0) * x G 2 3 (f 2) (f 3))
        + (∏ v, μ (f v)) * (x G 2 1 (f 2) (f 1) * x G 2 3 (f 2) (f 3))
        + (∏ v, μ (f v)) * (x G 3 0 (f 3) (f 0) * x G 3 1 (f 3) (f 1))
        + (∏ v, μ (f v)) * (x G 3 0 (f 3) (f 0) * x G 3 2 (f 3) (f 2))
        + (∏ v, μ (f v)) * (x G 3 1 (f 3) (f 1) * x G 3 2 (f 3) (f 2)))
      + ((∏ v, μ (f v)) * (x G 0 1 (f 0) (f 1) * x G 2 3 (f 2) (f 3))
        + (∏ v, μ (f v)) * (x G 0 2 (f 0) (f 2) * x G 1 3 (f 1) (f 3))
        + (∏ v, μ (f v)) * (x G 0 3 (f 0) (f 3) * x G 1 2 (f 1) (f 2)))
      - ((∏ v, μ (f v)) * (x G 0 1 (f 0) (f 1) * x G 0 2 (f 0) (f 2) * x G 1 2 (f 1) (f 2))
        + (∏ v, μ (f v)) * (x G 0 1 (f 0) (f 1) * x G 0 3 (f 0) (f 3) * x G 1 3 (f 1) (f 3))
        + (∏ v, μ (f v)) * (x G 0 2 (f 0) (f 2) * x G 0 3 (f 0) (f 3) * x G 2 3 (f 2) (f 3))
        + (∏ v, μ (f v)) * (x G 1 2 (f 1) (f 2) * x G 1 3 (f 1) (f 3) * x G 2 3 (f 2) (f 3)))
      - ((∏ v, μ (f v)) * (x G 2 0 (f 2) (f 0) * x G 0 1 (f 0) (f 1) * x G 1 3 (f 1) (f 3))
        + (∏ v, μ (f v)) * (x G 3 0 (f 3) (f 0) * x G 0 1 (f 0) (f 1) * x G 1 2 (f 1) (f 2))
        + (∏ v, μ (f v)) * (x G 1 0 (f 1) (f 0) * x G 0 2 (f 0) (f 2) * x G 2 3 (f 2) (f 3))
        + (∏ v, μ (f v)) * (x G 3 0 (f 3) (f 0) * x G 0 2 (f 0) (f 2) * x G 2 1 (f 2) (f 1))
        + (∏ v, μ (f v)) * (x G 1 0 (f 1) (f 0) * x G 0 3 (f 0) (f 3) * x G 3 2 (f 3) (f 2))
        + (∏ v, μ (f v)) * (x G 2 0 (f 2) (f 0) * x G 0 3 (f 0) (f 3) * x G 3 1 (f 3) (f 1))
        + (∏ v, μ (f v)) * (x G 0 1 (f 0) (f 1) * x G 1 2 (f 1) (f 2) * x G 2 3 (f 2) (f 3))
        + (∏ v, μ (f v)) * (x G 3 1 (f 3) (f 1) * x G 1 2 (f 1) (f 2) * x G 2 0 (f 2) (f 0))
        + (∏ v, μ (f v)) * (x G 0 1 (f 0) (f 1) * x G 1 3 (f 1) (f 3) * x G 3 2 (f 3) (f 2))
        + (∏ v, μ (f v)) * (x G 2 1 (f 2) (f 1) * x G 1 3 (f 1) (f 3) * x G 3 0 (f 3) (f 0))
        + (∏ v, μ (f v)) * (x G 0 2 (f 0) (f 2) * x G 2 3 (f 2) (f 3) * x G 3 1 (f 3) (f 1))
        + (∏ v, μ (f v)) * (x G 1 2 (f 1) (f 2) * x G 2 3 (f 2) (f 3) * x G 3 0 (f 3) (f 0)))
      + ((∏ v, μ (f v)) * (x G 0 1 (f 0) (f 1) * x G 1 2 (f 1) (f 2) * x G 2 3 (f 2) (f 3)
          * x G 3 0 (f 3) (f 0))
        + (∏ v, μ (f v)) * (x G 0 1 (f 0) (f 1) * x G 1 3 (f 1) (f 3) * x G 3 2 (f 3) (f 2)
          * x G 2 0 (f 2) (f 0))
        + (∏ v, μ (f v)) * (x G 0 2 (f 0) (f 2) * x G 2 1 (f 2) (f 1) * x G 1 3 (f 1) (f 3)
          * x G 3 0 (f 3) (f 0)))
      + 3 * ((∏ v, μ (f v)) * six G f)) := by
    rw [wF]
    refine sum_congr rfl fun f _ => ?_
    have h1 := indicator G hr f
    rw [point4 (e01 ..) (e01 ..) (e01 ..) (e01 ..) (e01 ..) (e01 ..) (hs f)] at h1
    have h2 : (if ∀ i j, ¬ G.Adj (i, f i) (j, f j) then ∏ v, μ (f v) else 0) = (∏ v, μ (f v)) *
        ((if ∀ i j, ¬ G.Adj (i, f i) (j, f j) then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      split_ifs <;> simp
    rw [h2, h1]
    push_cast
    simp only [← x_eq, six]
    rw [x_symm G 1 0, x_symm G 2 0, x_symm G 2 1, x_symm G 3 0, x_symm G 3 1, x_symm G 3 2]
    ring
  have h4 : ∑ f : Fin 4 → α, ∏ v, μ (f v) = (∑ a, μ a) ^ 4 := by
    rw [← Fintype.prod_sum fun (_ : Fin 4) a => μ a]; simp
  rw [h]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum (univ : Finset (Fin 4 → α)) _ (3 : ℝ)]
  rw [h4, ← wL_eq, wE_eq, wW_eq μ hr, wT_eq, wH_eq, wZ_eq, wM]
  rw [r_edge G μ (i := 0) (j := 1) (k := 2) (l := 3) (by decide),
    r_edge G μ (i := 0) (j := 2) (k := 1) (l := 3) (by decide),
    r_edge G μ (i := 0) (j := 3) (k := 1) (l := 2) (by decide),
    r_edge G μ (i := 1) (j := 2) (k := 0) (l := 3) (by decide),
    r_edge G μ (i := 1) (j := 3) (k := 0) (l := 2) (by decide),
    r_edge G μ (i := 2) (j := 3) (k := 0) (l := 1) (by decide),
    r_wedge G μ (i := 0) (j := 1) (k := 2) (l := 3) (by decide),
    r_wedge G μ (i := 0) (j := 1) (k := 3) (l := 2) (by decide),
    r_wedge G μ (i := 0) (j := 2) (k := 3) (l := 1) (by decide),
    r_wedge G μ (i := 1) (j := 0) (k := 2) (l := 3) (by decide),
    r_wedge G μ (i := 1) (j := 0) (k := 3) (l := 2) (by decide),
    r_wedge G μ (i := 1) (j := 2) (k := 3) (l := 0) (by decide),
    r_wedge G μ (i := 2) (j := 0) (k := 1) (l := 3) (by decide),
    r_wedge G μ (i := 2) (j := 0) (k := 3) (l := 1) (by decide),
    r_wedge G μ (i := 2) (j := 1) (k := 3) (l := 0) (by decide),
    r_wedge G μ (i := 3) (j := 0) (k := 1) (l := 2) (by decide),
    r_wedge G μ (i := 3) (j := 0) (k := 2) (l := 1) (by decide),
    r_wedge G μ (i := 3) (j := 1) (k := 2) (l := 0) (by decide)]
  rw [r_match G μ (i := 0) (j := 1) (k := 2) (l := 3) (by decide),
    r_match G μ (i := 0) (j := 2) (k := 1) (l := 3) (by decide),
    r_match G μ (i := 0) (j := 3) (k := 1) (l := 2) (by decide),
    r_tri G μ (i := 0) (j := 1) (k := 2) (l := 3) (by decide),
    r_tri G μ (i := 0) (j := 1) (k := 3) (l := 2) (by decide),
    r_tri G μ (i := 0) (j := 2) (k := 3) (l := 1) (by decide),
    r_tri G μ (i := 1) (j := 2) (k := 3) (l := 0) (by decide),
    r_path G μ (i := 2) (j := 0) (k := 1) (l := 3) (by decide),
    r_path G μ (i := 3) (j := 0) (k := 1) (l := 2) (by decide),
    r_path G μ (i := 1) (j := 0) (k := 2) (l := 3) (by decide),
    r_path G μ (i := 3) (j := 0) (k := 2) (l := 1) (by decide),
    r_path G μ (i := 1) (j := 0) (k := 3) (l := 2) (by decide),
    r_path G μ (i := 2) (j := 0) (k := 3) (l := 1) (by decide),
    r_path G μ (i := 0) (j := 1) (k := 2) (l := 3) (by decide),
    r_path G μ (i := 3) (j := 1) (k := 2) (l := 0) (by decide),
    r_path G μ (i := 0) (j := 1) (k := 3) (l := 2) (by decide),
    r_path G μ (i := 2) (j := 1) (k := 3) (l := 0) (by decide),
    r_path G μ (i := 0) (j := 2) (k := 3) (l := 1) (by decide),
    r_path G μ (i := 1) (j := 2) (k := 3) (l := 0) (by decide),
    r_square G μ (i := 0) (j := 1) (k := 2) (l := 3) (by decide),
    r_square G μ (i := 0) (j := 1) (k := 3) (l := 2) (by decide),
    r_square G μ (i := 0) (j := 2) (k := 1) (l := 3) (by decide)]
  ring

end FourRows

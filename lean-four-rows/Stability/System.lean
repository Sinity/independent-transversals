import Stability.Count
import Mathlib.Algebra.BigOperators.Field

/-!
# Four rows, stability: the theorem

`four_row_stability` is Theorem 1.1 of `paper/four-rows.pdf` in the definitions of
`ThreeRows/Statement.lean`, with the masses of wedges and triangles defined below.
-/

noncomputable section
namespace FourStability
open Finset ThreeRows Function
open scoped Classical

set_option linter.unusedSectionVars false

universe u
variable {V : Fin 4 → Type u} [∀ i, Fintype (V i)]

/-- The load of the label `v` in row `j`: the weight of the labels of row `j`, another row than
that of `v`, in conflict with `v`. -/
def rowLoad (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ) (v : Σ i, V i) (j : Fin 4) : ℝ :=
  ∑ w : V j with j ≠ v.1 ∧ G.Adj v ⟨j, w⟩, μ ⟨j, w⟩

/-- `W`, the weight of the wedges: a label and two labels of two other rows in conflict with it. -/
def wedgeWeight (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ) : ℝ :=
  ∑ v : Σ i, V i, μ v * ∑ p : Fin 4 × Fin 4 with p.1 < p.2, rowLoad G μ v p.1 * rowLoad G μ v p.2

/-- `T`, the weight of the triangles: three labels of different rows, any two in conflict. -/
def triangleWeight (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ) : ℝ :=
  ∑ t : Fin 4 × Fin 4 × Fin 4 with t.1 < t.2.1 ∧ t.2.1 < t.2.2,
    ∑ a : V t.1, ∑ b : V t.2.1, ∑ c : V t.2.2,
      if G.Adj ⟨_, a⟩ ⟨_, b⟩ ∧ G.Adj ⟨_, a⟩ ⟨_, c⟩ ∧ G.Adj ⟨_, b⟩ ⟨_, c⟩ then
        μ ⟨_, a⟩ * μ ⟨_, b⟩ * μ ⟨_, c⟩ else 0

variable {G : SimpleGraph (Σ i, V i)} {μ : (Σ i, V i) → ℝ}

/-- The triangle of three rows in a choice. -/
def tr (G : SimpleGraph (Σ i, V i)) (i j k : Fin 4) (x : ∀ i, V i) : ℝ :=
  r G i j x * r G i k x * r G j k x

section system
variable (h0 : ∀ v, 0 ≤ μ v) (h1 : ∀ i x, deg G μ i x ≤ 1) (h2 : ∀ i, rowWeight μ i = 2)
include h2

theorem two_com (t : Fin 6) {φ ψ : (∀ i, V i) → ℝ} (hφ : Free (K t) φ) (hψ : Free (L t) ψ) :
    mean μ (fun x => r G (I t) (J t) x * (com G μ (I t) (J t) (K t) x * φ x +
      com G μ (I t) (J t) (L t) x * ψ x)) =
    2 * mean μ (fun x => tr G (I t) (J t) (K t) x * φ x + tr G (I t) (J t) (L t) x * ψ x) := by
  obtain ⟨ij, ik, il, jk, jl, kl⟩ := rows t
  have a := com_edge (G := G) h2 ij ik jk hφ
  have b := com_edge (G := G) h2 ij il jl hψ
  simp only [mul_add, mean_add, tr]
  linarith

/-- Triangles, counted by their edges. -/
theorem triangle_sum : 3 * sumT (G := G) h0 h1 =
    mean μ (fun x => ∑ t, (tr G (I t) (J t) (K t) x + tr G (I t) (J t) (L t) x)) / 2 := by
  rw [mean_sum, sumT, mul_div_cancel₀ _ three_ne_zero, sum_div]
  refine Eq.trans (sum_conflicts (G := G) (μ := μ) fun t x => com G μ (I t) (J t) (K t) x +
    com G μ (I t) (J t) (L t) x) (sum_congr rfl fun t _ => ?_)
  have a := two_com (G := G) h2 t (free_const _ 1) (free_const _ 1)
  simp only [mul_one] at a
  rw [a]
  ring

theorem deficit_sum : 2 * sumD (G := G) h0 h1 =
    mean μ (fun x => ∑ t, (tr G (I t) (J t) (K t) x + tr G (I t) (J t) (L t) x) *
      (2 - deg G μ (I t) x - deg G μ (J t) x)) / 2 := by
  rw [mean_sum, sumD, mul_div_cancel₀ _ two_ne_zero, sum_div]
  refine Eq.trans (sum_conflicts (G := G) (μ := μ) fun t x => ((1 - deg G μ (I t) x) +
    (1 - deg G μ (J t) x)) * (com G μ (I t) (J t) (K t) x + com G μ (I t) (J t) (L t) x))
    (sum_congr rfl fun t _ => ?_)
  obtain ⟨ij, ik, il, jk, jl, kl⟩ := rows t
  have a := two_com (G := G) h2 t (φ := fun x => 2 - deg G μ (I t) x - deg G μ (J t) x)
    (ψ := fun x => 2 - deg G μ (I t) x - deg G μ (J t) x)
    (fun x v => by simp only [free_deg ik x v, free_deg jk x v])
    (fun x v => by simp only [free_deg il x v, free_deg jl x v])
  have b : mean μ (fun x => r G (I t) (J t) x * (((1 - deg G μ (I t) x) +
      (1 - deg G μ (J t) x)) * (com G μ (I t) (J t) (K t) x + com G μ (I t) (J t) (L t) x))) =
      _ := (mean_congr fun x => by ring).trans a
  rw [b, mean_congr (g := fun x => (tr G (I t) (J t) (K t) x + tr G (I t) (J t) (L t) x) *
      (2 - deg G μ (I t) x - deg G μ (J t) x)) fun x => by ring]
  ring

/-- Lemma 4.2. -/
theorem load_sum : ∑ p : Fin 6 × ∀ i, V i,
      (conflict (G := G) h0 h1 p).w * (conflict (G := G) h0 h1 p).tri =
    3 * sumT (G := G) h0 h1 - sumD (G := G) h0 h1 := by
  have D := deficit_sum (G := G) h0 h1 h2
  have e : ∑ p : Fin 6 × ∀ i, V i,
      (conflict (G := G) h0 h1 p).w * (conflict (G := G) h0 h1 p).tri =
      mean μ (fun x => ∑ t, (tr G (I t) (J t) (K t) x * ((ld G μ (I t) (K t) x +
          ld G μ (J t) (K t) x) + (ld G μ (I t) (L t) x + ld G μ (J t) (L t) x) / 2) +
        tr G (I t) (J t) (L t) x * ((ld G μ (I t) (L t) x +
          ld G μ (J t) (L t) x) + (ld G μ (I t) (K t) x + ld G μ (J t) (K t) x) / 2))) / 2 := by
    rw [mean_sum, sum_div]
    refine Eq.trans (sum_conflicts (G := G) (μ := μ) fun t x =>
      com G μ (I t) (J t) (K t) x * (ld G μ (I t) (K t) x + ld G μ (J t) (K t) x) +
      com G μ (I t) (J t) (L t) x * (ld G μ (I t) (L t) x + ld G μ (J t) (L t) x) +
      (com G μ (I t) (J t) (K t) x * (ld G μ (I t) (L t) x + ld G μ (J t) (L t) x) +
      com G μ (I t) (J t) (L t) x * (ld G μ (I t) (K t) x + ld G μ (J t) (K t) x)) / 2)
      (sum_congr rfl fun t _ => ?_)
    obtain ⟨ij, ik, il, jk, jl, kl⟩ := rows t
    have a := two_com (G := G) h2 t
      (φ := fun x => (ld G μ (I t) (K t) x + ld G μ (J t) (K t) x) +
        (ld G μ (I t) (L t) x + ld G μ (J t) (L t) x) / 2)
      (ψ := fun x => (ld G μ (I t) (L t) x + ld G μ (J t) (L t) x) +
        (ld G μ (I t) (K t) x + ld G μ (J t) (K t) x) / 2)
      (fun x v => by simp only [free_ld ik x v, free_ld jk x v])
      (fun x v => by simp only [free_ld il x v, free_ld jl x v])
    rw [mean_congr (g := fun x => r G (I t) (J t) x * (com G μ (I t) (J t) (K t) x *
      ((ld G μ (I t) (K t) x + ld G μ (J t) (K t) x) +
        (ld G μ (I t) (L t) x + ld G μ (J t) (L t) x) / 2) + com G μ (I t) (J t) (L t) x *
      ((ld G μ (I t) (L t) x + ld G μ (J t) (L t) x) +
        (ld G μ (I t) (K t) x + ld G μ (J t) (K t) x) / 2))) fun x => by ring, a]
    ring
  have key : mean μ (fun x => ∑ t, (tr G (I t) (J t) (K t) x * ((ld G μ (I t) (K t) x +
          ld G μ (J t) (K t) x) + (ld G μ (I t) (L t) x + ld G μ (J t) (L t) x) / 2) +
        tr G (I t) (J t) (L t) x * ((ld G μ (I t) (L t) x +
          ld G μ (J t) (L t) x) + (ld G μ (I t) (K t) x + ld G μ (J t) (K t) x) / 2))) =
      mean μ (fun x => ∑ t, (tr G (I t) (J t) (K t) x + tr G (I t) (J t) (L t) x)) -
        mean μ (fun x => ∑ t, (tr G (I t) (J t) (K t) x + tr G (I t) (J t) (L t) x) *
          (2 - deg G μ (I t) x - deg G μ (J t) x)) / 2 := by
    rw [← mean_div, ← mean_sub]
    refine mean_congr fun x => ?_
    simp only [Fin.sum_univ_six, tr, I, J, K, L, Matrix.cons_val, deg, Fin.sum_univ_four, ld_self,
    r_symm (G := G) 1 0 x, r_symm (G := G) 2 0 x, r_symm (G := G) 3 0 x, r_symm (G := G) 2 1 x,
    r_symm (G := G) 3 1 x, r_symm (G := G) 3 2 x]
    ring
  rw [e, key, triangle_sum h0 h1 h2]
  linarith

/-- The expansion (2.1). -/
theorem expansion : mean μ (free G) = 16 - 4 * (links G μ).E + (links G μ).M +
    2 * (sumW (G := G) h0 h1 - sumT (G := G) h0 h1) + mean μ (conn G) := by
  have hW : sumW (G := G) h0 h1 = mean μ (fun x => ∑ t, (r G (I t) (J t) x *
      (r G (I t) (K t) x + r G (I t) (L t) x + r G (J t) (K t) x + r G (J t) (L t) x))) / 4 := by
    rw [mean_sum, sum_div]
    refine Eq.trans (sum_conflicts (G := G) (μ := μ) fun t x => (ld G μ (I t) (K t) x +
      ld G μ (I t) (L t) x + ld G μ (J t) (K t) x + ld G μ (J t) (L t) x) / 2)
      (sum_congr rfl fun t _ => congrArg (· / 4) ?_)
    obtain ⟨ij, ik, il, jk, jl, kl⟩ := rows t
    have a := mean_r (G := G) h2 ik (free_r (G := G) ik jk)
    have b := mean_r (G := G) h2 il (free_r (G := G) il jl)
    have c := mean_r (G := G) h2 jk (free_r (G := G) ik jk)
    have d := mean_r (G := G) h2 jl (free_r (G := G) il jl)
    have e1 : mean μ (fun x => r G (I t) (J t) x * ((ld G μ (I t) (K t) x +
        ld G μ (I t) (L t) x + ld G μ (J t) (K t) x + ld G μ (J t) (L t) x) / 2)) =
        (mean μ (fun x => ld G μ (I t) (K t) x * r G (I t) (J t) x) +
        mean μ (fun x => ld G μ (I t) (L t) x * r G (I t) (J t) x) +
        mean μ (fun x => ld G μ (J t) (K t) x * r G (I t) (J t) x) +
        mean μ (fun x => ld G μ (J t) (L t) x * r G (I t) (J t) x)) / 2 := by
      rw [← mean_add, ← mean_add, ← mean_add, ← mean_div]
      exact mean_congr fun x => by ring
    have e2 : mean μ (fun x => r G (I t) (J t) x * (r G (I t) (K t) x + r G (I t) (L t) x +
        r G (J t) (K t) x + r G (J t) (L t) x)) =
        mean μ (fun x => r G (I t) (K t) x * r G (I t) (J t) x) +
        mean μ (fun x => r G (I t) (L t) x * r G (I t) (J t) x) +
        mean μ (fun x => r G (J t) (K t) x * r G (I t) (J t) x) +
        mean μ (fun x => r G (J t) (L t) x * r G (I t) (J t) x) := by
      rw [← mean_add, ← mean_add, ← mean_add]
      exact mean_congr fun x => by ring
    rw [e1, e2, a, b, c, d]
    ring
  have hT := triangle_sum (G := G) h0 h1 h2
  have hE : (links G μ).E = mean μ (fun x => ∑ t, r G (I t) (J t) x) / 4 := by
    rw [mean_sum]
    simp only [Fin.sum_univ_six, links, Q4.Links.E]
    have m : ∀ t, mean μ (fun x => r G (I t) (J t) x) = 4 * link G μ (I t) (J t) :=
      fun t => mean_link h2 (rows t).1
    simp only [m]
    simp only [I, J, Matrix.cons_val]
    ring
  have hM : (links G μ).M = mean μ (fun x => r G 0 1 x * r G 2 3 x) +
      mean μ (fun x => r G 0 2 x * r G 1 3 x) + mean μ (fun x => r G 0 3 x * r G 1 2 x) := by
    rw [mean_disjoint h2 (i := 0) (j := 1) (k := 2) (l := 3) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
      mean_disjoint h2 (i := 0) (j := 2) (k := 1) (l := 3) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
      mean_disjoint h2 (i := 0) (j := 3) (k := 1) (l := 2) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]
    rfl
  have hT' : sumT (G := G) h0 h1 =
      mean μ (fun x => ∑ t, (tr G (I t) (J t) (K t) x + tr G (I t) (J t) (L t) x)) / 6 := by
    linarith
  rw [hW, hT', hE, hM, ← mean_one h2]
  have c4 : mean μ (free G) = mean μ (fun _ => 1) - mean μ (fun x => ∑ t, r G (I t) (J t) x) +
      (mean μ (fun x => r G 0 1 x * r G 2 3 x) + mean μ (fun x => r G 0 2 x * r G 1 3 x) +
        mean μ (fun x => r G 0 3 x * r G 1 2 x)) +
      (mean μ (fun x => ∑ t, (r G (I t) (J t) x * (r G (I t) (K t) x + r G (I t) (L t) x +
        r G (J t) (K t) x + r G (J t) (L t) x))) / 2 -
      mean μ (fun x => ∑ t, (tr G (I t) (J t) (K t) x + tr G (I t) (J t) (L t) x)) / 3) +
      mean μ (conn G) := by
    rw [← mean_div, ← mean_div, ← mean_sub, ← mean_sub, ← mean_add, ← mean_add, ← mean_add,
      ← mean_add, ← mean_add]
    refine mean_congr fun x => ?_
    simp only [Fin.sum_univ_six, tr, I, J, K, L, Matrix.cons_val, free, conn,
    r_symm (G := G) 1 0 x, r_symm (G := G) 2 0 x, r_symm (G := G) 3 0 x, r_symm (G := G) 2 1 x,
    r_symm (G := G) 3 1 x, r_symm (G := G) 3 2 x]
    ring
  rw [c4]
  ring

/-- The theorem in the notation of this file. -/
theorem core : 2 + 2 * (links G μ).Δ + 3 * (sumW (G := G) h0 h1 - sumT (G := G) h0 h1) / 4 ≤
    mean μ (free G) := by
  have lk : ∀ i j, 0 ≤ link G μ i j := fun i j => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (h0 _) (h0 _)) (adj_nonneg _ _)
  have rowb : ∀ i, 0 ≤ 2 - ∑ j, link G μ i j := fun i => by
    have a := mean_mono (μ := μ) h0 (f := deg G μ i) (g := fun _ => 1) (h1 i)
    rw [mean_deg h2, mean_one h2] at a
    linarith
  have tree : -mean μ (conn G) ≤ sumH (G := G) h0 h1 + sumA (G := G) h0 h1 -
      ∑ p : Fin 6 × ∀ i, V i,
        (conflict (G := G) h0 h1 p).w * (conflict (G := G) h0 h1 p).charge := by
    rw [path_sum h0 h1 h2, star_sum h0 h1 h2, charge_sum h0 h1 h2, ← mean_div, ← mean_add,
      ← mean_sub, ← mean_neg]
    exact mean_mono h0 conn_bound
  have counts : Q4.Counts univ (conflict (G := G) h0 h1) (sumW (G := G) h0 h1)
      (sumT (G := G) h0 h1) (sumH (G := G) h0 h1) (sumA (G := G) h0 h1) (sumQ (G := G) h0 h1)
      (mean μ (conn G)) :=
    { wedge := rfl
      common := (mul_div_cancel₀ _ three_ne_zero).symm
      path := rfl
      star := (mul_div_cancel₀ _ three_ne_zero).symm
      prod := rfl
      squares := square_sum h0 h1 h2
      tree := tree }
  have r0 := rowb 0
  have r1 := rowb 1
  have r2 := rowb 2
  have r3 := rowb 3
  simp only [Fin.sum_univ_four, link_self, link_symm (G := G) (μ := μ) 1 0,
    link_symm (G := G) (μ := μ) 2 0, link_symm (G := G) (μ := μ) 3 0,
    link_symm (G := G) (μ := μ) 2 1, link_symm (G := G) (μ := μ) 3 1,
    link_symm (G := G) (μ := μ) 3 2] at r0 r1 r2 r3
  have deficits : Q4.Deficits univ (conflict (G := G) h0 h1) (links G μ) (sumT (G := G) h0 h1)
      (sumD (G := G) h0 h1) :=
    { d1 := by simp only [Q4.Links.δ₁, links]; linarith
      d2 := by simp only [Q4.Links.δ₂, links]; linarith
      d3 := by simp only [Q4.Links.δ₃, links]; linarith
      d4 := by simp only [Q4.Links.δ₄, links]; linarith
      mass := mass_sum h0 h1 h2
      rect := rect_sum h0 h1 h2
      cauchy := cauchy_sum h0 h1 h2
      twice := (mul_div_cancel₀ _ two_ne_zero).symm
      tri := load_sum h0 h1 h2 }
  refine (Q4.quarter (F := mean μ (free G)) counts (C := sumW (G := G) h0 h1 - sumT (G := G) h0 h1)
    (P₂ := mean μ (free G) - 2 - 2 * (links G μ).Δ - (sumW (G := G) h0 h1 - sumT (G := G) h0 h1))
    rfl ?_ ?_ (fun _ => deficits) (by ring)).2
  · rw [expansion h0 h1 h2, Q4.Links.Δ]
    ring
  · unfold Q4.Links.M links
    exact add_nonneg (add_nonneg (mul_nonneg (lk _ _) (lk _ _)) (mul_nonneg (lk _ _) (lk _ _)))
      (mul_nonneg (lk _ _) (lk _ _))

omit h2 in
theorem ld_eq (i j : Fin 4) (x : ∀ i, V i) : ld G μ i j x = rowLoad G μ ⟨i, x i⟩ j := by
  simp only [ld, rowLoad, adj, sum_filter, mul_ite, mul_one, mul_zero]

/-- A function of the label of one row. -/
theorem mean_row (i : Fin 4) (g : V i → ℝ) :
    mean μ (fun x => g (x i)) = 8 * ∑ v, μ ⟨i, v⟩ * g v := by
  have a := mean_update h2 i (fun x : ∀ i, V i => g (x i))
  simp only [update_self] at a
  rw [mean_const h2] at a
  linarith

/-- A function of the labels of three rows. -/
theorem mean_three {i j k : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (g : V i → V j → V k → ℝ) : mean μ (fun x => g (x i) (x j) (x k)) =
      2 * ∑ a, μ ⟨i, a⟩ * ∑ b, μ ⟨j, b⟩ * ∑ c, μ ⟨k, c⟩ * g a b c := by
  have a := mean_update h2 k (fun x : ∀ i, V i => g (x i) (x j) (x k))
  have b := mean_update h2 j (fun x : ∀ i, V i => ∑ c, μ ⟨k, c⟩ * g (x i) (x j) c)
  have c := mean_row h2 i fun a => ∑ b, μ ⟨j, b⟩ * ∑ c, μ ⟨k, c⟩ * g a b c
  simp only [update_self, update_of_ne ik, update_of_ne jk] at a
  simp only [update_self, update_of_ne ij] at b
  linarith

theorem wedge_eq : sumW (G := G) h0 h1 = wedgeWeight G μ := by
  rw [wedge_sides h0 h1 h2, wedgeWeight, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  have a := mean_row (μ := μ) h2 i fun v => ∑ p : Fin 4 × Fin 4 with p.1 < p.2,
    rowLoad G μ ⟨i, v⟩ p.1 * rowLoad G μ ⟨i, v⟩ p.2
  have b : mean μ (fun x => ∑ j, ld G μ i j x * ((deg G μ i x - ld G μ i j x) / 2)) =
      mean μ (fun x => ∑ p : Fin 4 × Fin 4 with p.1 < p.2,
        rowLoad G μ ⟨i, x i⟩ p.1 * rowLoad G μ ⟨i, x i⟩ p.2) := mean_congr fun x => by
    simp only [deg, ld_eq, sum_filter, Fintype.sum_prod_type, Fin.sum_univ_four]
    simp
    ring
  rw [b, a]
  ring

omit h2 in
theorem tr_ite {i j k : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a : V i) (b : V j)
    (c : V k) : adj G ⟨i, a⟩ ⟨j, b⟩ * adj G ⟨i, a⟩ ⟨k, c⟩ * adj G ⟨j, b⟩ ⟨k, c⟩ =
      if G.Adj ⟨i, a⟩ ⟨j, b⟩ ∧ G.Adj ⟨i, a⟩ ⟨k, c⟩ ∧ G.Adj ⟨j, b⟩ ⟨k, c⟩ then 1 else 0 := by
  by_cases h : G.Adj ⟨i, a⟩ ⟨j, b⟩ <;> by_cases h' : G.Adj ⟨i, a⟩ ⟨k, c⟩ <;>
    by_cases h'' : G.Adj ⟨j, b⟩ ⟨k, c⟩ <;>
    simp [adj, h, h', h'', ij.symm, ik.symm, jk.symm]

theorem tr_mean {i j k : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    mean μ (tr G i j k) = 2 * ∑ a : V i, ∑ b : V j, ∑ c : V k,
      if G.Adj ⟨i, a⟩ ⟨j, b⟩ ∧ G.Adj ⟨i, a⟩ ⟨k, c⟩ ∧ G.Adj ⟨j, b⟩ ⟨k, c⟩ then
        μ ⟨i, a⟩ * μ ⟨j, b⟩ * μ ⟨k, c⟩ else 0 := by
  refine (mean_three h2 ij ik jk fun a b c => adj G ⟨i, a⟩ ⟨j, b⟩ * adj G ⟨i, a⟩ ⟨k, c⟩ *
    adj G ⟨j, b⟩ ⟨k, c⟩).trans (congrArg (2 * ·) ?_)
  simp only [tr_ite ij ik jk, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  split_ifs <;> ring

theorem triangle_eq : sumT (G := G) h0 h1 = triangleWeight G μ := by
  have a := triangle_sum (G := G) h0 h1 h2
  have b : mean μ (fun x => ∑ t, (tr G (I t) (J t) (K t) x + tr G (I t) (J t) (L t) x)) =
      3 * (mean μ (tr G 0 1 2) + mean μ (tr G 0 1 3) + mean μ (tr G 0 2 3) +
        mean μ (tr G 1 2 3)) := by
    change _ = 3 * (mean μ (fun x => tr G 0 1 2 x) + mean μ (fun x => tr G 0 1 3 x) +
      mean μ (fun x => tr G 0 2 3 x) + mean μ (fun x => tr G 1 2 3 x))
    rw [← mean_add, ← mean_add, ← mean_add, ← mean_mul]
    refine mean_congr fun x => ?_
    simp only [Fin.sum_univ_six, tr, I, J, K, L, Matrix.cons_val,
    r_symm (G := G) 1 0 x, r_symm (G := G) 2 0 x, r_symm (G := G) 3 0 x, r_symm (G := G) 2 1 x,
    r_symm (G := G) 3 1 x, r_symm (G := G) 3 2 x]
    ring
  rw [b, tr_mean h2 (by decide) (by decide) (by decide),
    tr_mean h2 (by decide) (by decide) (by decide),
    tr_mean h2 (by decide) (by decide) (by decide),
    tr_mean h2 (by decide) (by decide) (by decide)] at a
  unfold triangleWeight
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]
  simp only [show ¬((0 : Fin 4) < 0) by decide, show (0 : Fin 4) < 1 by decide,
    show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide,
    show ¬((1 : Fin 4) < 0) by decide, show ¬((1 : Fin 4) < 1) by decide,
    show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide,
    show ¬((2 : Fin 4) < 0) by decide, show ¬((2 : Fin 4) < 1) by decide,
    show ¬((2 : Fin 4) < 2) by decide, show (2 : Fin 4) < 3 by decide,
    show ¬((3 : Fin 4) < 0) by decide, show ¬((3 : Fin 4) < 1) by decide,
    show ¬((3 : Fin 4) < 2) by decide, show ¬((3 : Fin 4) < 3) by decide,
    and_false, and_true, ite_true, ite_false, zero_add, add_zero]
  linarith

omit h2 in
theorem conflict_eq : conflictWeight G μ = (links G μ).E := by
  have a : conflictWeight G μ = ∑ i, ∑ j, if i < j then link G μ i j else 0 := by
    unfold conflictWeight
    rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_sigma]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      by_cases h' : G.Adj ⟨i, u⟩ ⟨j, v⟩ <;> simp [adj, h, h', h.ne']
    · simp [h]
  rw [a]
  simp [Fin.sum_univ_four, links, Q4.Links.E]
  ring

omit h2 in
theorem free_eq : mean μ (free G) = freeWeight G μ := by
  unfold mean freeWeight
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · have z : ∀ i j, i ≠ j → r G i j x = 0 := fun i j ij => by simp [r, adj, h i j ij]
    simp [free, z, wt]
  · suffices free G x = 0 by rw [this, mul_zero]
    unfold IsFree at h
    push Not at h
    obtain ⟨i, j, ij, hh⟩ := h
    have o : r G i j x = 1 := by simp [r, adj, hh, ij.symm]
    have o' : r G j i x = 1 := by rw [r_symm, o]
    unfold free
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij |
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at o o'; simp [o, o'])

omit h2 in
theorem deg_eq_degree (i : Fin 4) (x : ∀ i, V i) : deg G μ i x = degree G μ ⟨i, x i⟩ := by
  unfold degree deg ld adj
  rw [sum_filter, Fintype.sum_sigma]
  simp only [mul_ite, mul_one, mul_zero]
end system

/-- **Four rows, stability** (Theorem 1.1): four rows of weight `2`, no negative weight, and every
label has conflicts of total weight at most `1`. Then
`F ≥ 2 + 2 (4 - E) + (3 / 4) (W - T)`. -/
theorem four_row_stability (h0 : ∀ v, 0 ≤ μ v) (h2 : ∀ i, rowWeight μ i = 2)
    (hd : ∀ v, degree G μ v ≤ 1) :
    2 + 2 * (4 - conflictWeight G μ) + 3 / 4 * (wedgeWeight G μ - triangleWeight G μ) ≤
      freeWeight G μ := by
  have h1 : ∀ i x, deg G μ i x ≤ 1 := fun i x => (deg_eq_degree i x).trans_le (hd _)
  have h := core (G := G) h0 h1 h2
  rw [wedge_eq h0 h1 h2, triangle_eq h0 h1 h2, free_eq, Q4.Links.Δ, ← conflict_eq] at h
  linarith

/-- The second inequality of Theorem 1.1: `W - T ≥ (2 / 3) W`, as a triangle has three wedges. -/
theorem triangle_le (h0 : ∀ v, 0 ≤ μ v) (h2 : ∀ i, rowWeight μ i = 2)
    (hd : ∀ v, degree G μ v ≤ 1) : 3 * triangleWeight G μ ≤ wedgeWeight G μ := by
  have h1 : ∀ i x, deg G μ i x ≤ 1 := fun i x => (deg_eq_degree i x).trans_le (hd _)
  rw [← wedge_eq h0 h1 h2, ← triangle_eq h0 h1 h2, sumT, mul_div_cancel₀ _ three_ne_zero]
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (Q4.Link.common_le _) (Q4.Link.hw _)

end FourStability
end

import Stability.Host

/-!
# Four rows, stability: counting

The six conflicts of a choice, with their loads, satisfy the assumptions of `Q4.quarter`.
-/

noncomputable section
namespace FourStability
open Finset ThreeRows Function
open scoped Classical

set_option linter.unusedSectionVars false

universe u
variable {V : Fin 4 → Type u} [∀ i, Fintype (V i)]
variable {G : SimpleGraph (Σ i, V i)} {μ : (Σ i, V i) → ℝ}

/-- Lemma 2.1: all graphs on four labels. -/
theorem tree_cases (r01 r02 r03 r12 r13 r23 : ℝ)
    (h01 : r01 = 0 ∨ r01 = 1)
    (h02 : r02 = 0 ∨ r02 = 1)
    (h03 : r03 = 0 ∨ r03 = 1)
    (h12 : r12 = 0 ∨ r12 = 1)
    (h13 : r13 = 0 ∨ r13 = 1)
    (h23 : r23 = 0 ∨ r23 = 1) :
    -((1 - r01) * (1 - r02) * (1 - r03) * (1 - r12) * (1 - r13) * (1 - r23) - (1 - (r01 + r02 +
      r03 + r12 + r13 + r23) + (r01 * r23 + r02 * r13 + r03 * r12) + (((r01 * r02 + r01 * r12 +
      r02 * r12) + (r01 * r03 + r01 * r13 + r03 * r13) + (r02 * r03 + r02 * r23 + r03 * r23) +
      (r12 * r13 + r12 * r23 + r13 * r23)) - (r01 * r02 * r12 + r01 * r03 * r13 + r02 * r03 * r23
      + r12 * r13 * r23)))) ≤
      ((r01 * r02 * r13 + r01 * r03 * r12) + (r02 * r01 * r23 + r02 * r03 * r12) + (r03 * r01 *
        r23 + r03 * r02 * r13) + (r12 * r01 * r23 + r12 * r13 * r02) + (r13 * r01 * r23 + r13 *
        r12 * r03) + (r23 * r02 * r13 + r23 * r12 * r03)) +
      (r01 * r02 * r03 + r01 * r12 * r13 + r02 * r12 * r23 + r03 * r13 * r23) -
      (((r01 * r02 * r12 * (r03 + r13) + r01 * r03 * r13 * (r02 + r12)) + (r02 * r01 * r12 * (r03
        + r23) + r02 * r03 * r23 * (r01 + r12)) + (r03 * r01 * r13 * (r02 + r23) + r03 * r02 * r23
        * (r01 + r13)) + (r12 * r01 * r02 * (r13 + r23) + r12 * r13 * r23 * (r01 + r02)) + (r13 *
        r01 * r03 * (r12 + r23) + r13 * r12 * r23 * (r01 + r03)) + (r23 * r02 * r03 * (r12 + r13)
        + r23 * r12 * r13 * (r02 + r03))) / 2 -
        (r01 * r02 * r12 * (r03 * r13) + r02 * r01 * r12 * (r03 * r23) + r03 * r01 * r13 * (r02 *
          r23) + r12 * r01 * r02 * (r13 * r23) + r13 * r01 * r03 * (r12 * r23) + r23 * r02 * r03 *
          (r12 * r13)) / 3) := by
  rcases h01 with rfl | rfl <;> rcases h02 with rfl | rfl <;> rcases h03 with rfl | rfl <;>
    rcases h12 with rfl | rfl <;> rcases h13 with rfl | rfl <;> rcases h23 with rfl | rfl <;>
    norm_num

theorem mean_congr {f g : (∀ i, V i) → ℝ} (h : ∀ x, f x = g x) : mean μ f = mean μ g :=
  congrArg _ (funext h)

theorem mean_sum {ι : Type*} (s : Finset ι) (f : ι → (∀ i, V i) → ℝ) :
    mean μ (fun x => ∑ t ∈ s, f t x) = ∑ t ∈ s, mean μ (f t) := by
  simp only [mean, mul_sum]
  exact sum_comm

/-- The sum of the loads of the label of row `i`. -/
def deg (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ) (i : Fin 4) (x : ∀ i, V i) : ℝ :=
  ∑ j, ld G μ i j x

theorem ld_self (i : Fin 4) (x : ∀ i, V i) : ld G μ i i x = 0 := by
  simp [ld, adj]

theorem free_deg {i k : Fin 4} (h : i ≠ k) : Free k (deg G μ i) := fun x v => by
  simp only [deg, free_ld h x v]

theorem Free.add {k : Fin 4} {f g : (∀ i, V i) → ℝ} (hf : Free k f) (hg : Free k g) :
    Free k (fun x => f x + g x) := fun x v => by simp only [hf x v, hg x v]

section edge
variable (h2 : ∀ i, rowWeight μ i = 2) {i j k l : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
  (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
include h2

include ij ik il jk jl kl in
theorem path_edge : mean μ (fun x => r G i j x * (ld G μ i k x * ld G μ j l x)) =
    4 * mean μ (fun x => r G i j x * r G i k x * r G j l x) := by
  have a := mean_r (G := G) h2 ik ((free_r (G := G) ik jk).mul (free_r (G := G) jk kl.symm))
  have b := mean_r (G := G) h2 jl ((free_ld (G := G) (μ := μ) (j := k) il).mul
    (free_r (G := G) il jl))
  have c : mean μ (fun x => r G i j x * r G i k x * r G j l x) =
      mean μ (fun x => r G i k x * (r G i j x * r G j l x)) := mean_congr fun x => by ring
  have d : mean μ (fun x => ld G μ i k x * (r G i j x * r G j l x)) =
      mean μ (fun x => r G j l x * (ld G μ i k x * r G i j x)) := mean_congr fun x => by ring
  have e : mean μ (fun x => r G i j x * (ld G μ i k x * ld G μ j l x)) =
      mean μ (fun x => ld G μ j l x * (ld G μ i k x * r G i j x)) := mean_congr fun x => by ring
  linarith

include ij ik il jk jl kl in
theorem star_edge : mean μ (fun x => r G i j x * (ld G μ i k x * ld G μ i l x)) =
    4 * mean μ (fun x => r G i j x * r G i k x * r G i l x) := by
  have a := mean_r (G := G) h2 ik ((free_r (G := G) ik jk).mul (free_r (G := G) ik kl.symm))
  have b := mean_r (G := G) h2 il ((free_ld (G := G) (μ := μ) (j := k) il).mul
    (free_r (G := G) il jl))
  have c : mean μ (fun x => r G i j x * r G i k x * r G i l x) =
      mean μ (fun x => r G i k x * (r G i j x * r G i l x)) := mean_congr fun x => by ring
  have d : mean μ (fun x => ld G μ i k x * (r G i j x * r G i l x)) =
      mean μ (fun x => r G i l x * (ld G μ i k x * r G i j x)) := mean_congr fun x => by ring
  have e : mean μ (fun x => r G i j x * (ld G μ i k x * ld G μ i l x)) =
      mean μ (fun x => ld G μ i l x * (ld G μ i k x * r G i j x)) := mean_congr fun x => by ring
  linarith

include ij ik jk in
theorem com_edge {g : (∀ i, V i) → ℝ} (hg : Free k g) :
    mean μ (fun x => r G i j x * (com G μ i j k x * g x)) =
      2 * mean μ (fun x => r G i j x * r G i k x * r G j k x * g x) := by
  have a := mean_com (G := G) h2 ik jk ((free_r (G := G) ik jk).mul hg)
  have c : mean μ (fun x => r G i j x * r G i k x * r G j k x * g x) =
      mean μ (fun x => r G i k x * r G j k x * (r G i j x * g x)) := mean_congr fun x => by ring
  have d : mean μ (fun x => r G i j x * (com G μ i j k x * g x)) =
      mean μ (fun x => com G μ i j k x * (r G i j x * g x)) := mean_congr fun x => by ring
  linarith

include ij ik il jk jl kl in
theorem ext_edge : mean μ (fun x => r G i j x * (com G μ i j k x * ld G μ i l x)) =
    4 * mean μ (fun x => r G i j x * r G i k x * r G j k x * r G i l x) := by
  have a := mean_r (G := G) h2 il (((free_r (G := G) il jl).mul
    (free_r (G := G) il kl)).mul (free_r (G := G) jl kl))
  have b := com_edge (G := G) h2 ij ik jk (free_ld (G := G) (μ := μ) (j := l) ik)
  have c : mean μ (fun x => r G i j x * r G i k x * r G j k x * r G i l x) =
      mean μ (fun x => r G i l x * (r G i j x * r G i k x * r G j k x)) :=
    mean_congr fun x => by ring
  have d : mean μ (fun x => r G i j x * r G i k x * r G j k x * ld G μ i l x) =
      mean μ (fun x => ld G μ i l x * (r G i j x * r G i k x * r G j k x)) :=
    mean_congr fun x => by ring
  linarith

include ij ik il jk jl kl in
theorem pq_edge : mean μ (fun x => r G i j x * (com G μ i j k x * com G μ i j l x)) =
    4 * mean μ (fun x => r G i j x * r G i k x * r G j k x * (r G i l x * r G j l x)) := by
  have a := mean_com (G := G) h2 il jl (((free_r (G := G) il jl).mul
    (free_r (G := G) il kl)).mul (free_r (G := G) jl kl))
  have b := com_edge (G := G) h2 ij ik jk (free_com (G := G) (μ := μ) (l := l) ik jk)
  have c : mean μ (fun x => r G i j x * r G i k x * r G j k x * (r G i l x * r G j l x)) =
      mean μ (fun x => r G i l x * r G j l x * (r G i j x * r G i k x * r G j k x)) :=
    mean_congr fun x => by ring
  have d : mean μ (fun x => r G i j x * r G i k x * r G j k x * com G μ i j l x) =
      mean μ (fun x => com G μ i j l x * (r G i j x * r G i k x * r G j k x)) :=
    mean_congr fun x => by ring
  linarith

include ij in
theorem side_edge {g : (∀ i, V i) → ℝ} (hg : Free i g) :
    mean μ (fun x => r G i j x * g x) = mean μ (fun x => ld G μ j i x * g x) / 2 := by
  rw [← mean_r (G := G) h2 ij.symm hg]
  exact mean_congr fun x => by rw [r_symm]

include ij in
theorem mean_link : mean μ (r G i j) = 4 * link G μ i j := by
  have a := mean_r (G := G) h2 ij (free_const j 1)
  have b := mean_ld (G := G) h2 i j (free_const i 1)
  simp only [mul_one] at a b
  change mean μ (fun x => r G i j x) = _
  rw [a, b, mean_one h2]
  ring

theorem mean_load : mean μ (ld G μ i j) = 8 * link G μ i j := by
  have b := mean_ld (G := G) h2 i j (free_const i 1)
  simp only [mul_one] at b
  change mean μ (fun x => ld G μ i j x) = _
  rw [b, mean_one h2]
  ring

include ij ik il jk jl kl in
theorem mean_disjoint : mean μ (fun x => r G i j x * r G k l x) = link G μ i j * link G μ k l := by
  rw [mean_r h2 ij (free_r jk.symm jl.symm), mean_ld h2 i j (free_r ik.symm il.symm)]
  rw [mean_link h2 kl]
  ring
end edge

/-- The six conflicts and the two other rows. -/
def I : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def J : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
def K : Fin 6 → Fin 4 := ![2, 1, 1, 0, 0, 0]
def L : Fin 6 → Fin 4 := ![3, 3, 2, 3, 2, 1]

theorem rows (t : Fin 6) : I t ≠ J t ∧ I t ≠ K t ∧ I t ≠ L t ∧ J t ≠ K t ∧ J t ≠ L t ∧
    K t ≠ L t := by
  revert t; decide

theorem deg_eq (t : Fin 6) (x : ∀ i, V i) :
    deg G μ (I t) x = ld G μ (I t) (J t) x + ld G μ (I t) (K t) x + ld G μ (I t) (L t) x ∧
    deg G μ (J t) x = ld G μ (J t) (I t) x + ld G μ (J t) (K t) x + ld G μ (J t) (L t) x := by
  fin_cases t <;> simp [deg, Fin.sum_univ_four, I, J, K, L, ld_self] <;>
    (try constructor) <;> ring

section system
variable (h0 : ∀ v, 0 ≤ μ v) (h1 : ∀ i x, deg G μ i x ≤ 1)
include h0

theorem ld_nonneg (i j : Fin 4) (x : ∀ i, V i) : 0 ≤ ld G μ i j x :=
  sum_nonneg fun _ _ => mul_nonneg (h0 _) (adj_nonneg _ _)

theorem com_nonneg (i j k : Fin 4) (x : ∀ i, V i) : 0 ≤ com G μ i j k x :=
  sum_nonneg fun _ _ => mul_nonneg (h0 _) (mul_nonneg (adj_nonneg _ _) (adj_nonneg _ _))

theorem com_le_left (i j k : Fin 4) (x : ∀ i, V i) : com G μ i j k x ≤ ld G μ i k x :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (adj_nonneg _ _) (adj_le _ _)) (h0 _)

theorem com_le_right (i j k : Fin 4) (x : ∀ i, V i) : com G μ i j k x ≤ ld G μ j k x :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (adj_nonneg _ _) (adj_le _ _)) (h0 _)

/-- The conflict `t` of the choice `x`. -/
def conflict (p : Fin 6 × ∀ i, V i) : Q4.Link where
  w := wt μ p.2 * r G (I p.1) (J p.1) p.2 / 4
  a := ld G μ (I p.1) (K p.1) p.2
  b := ld G μ (I p.1) (L p.1) p.2
  c := ld G μ (J p.1) (K p.1) p.2
  d := ld G μ (J p.1) (L p.1) p.2
  p := com G μ (I p.1) (J p.1) (K p.1) p.2
  q := com G μ (I p.1) (J p.1) (L p.1) p.2
  α := ld G μ (I p.1) (J p.1) p.2
  β := ld G μ (J p.1) (I p.1) p.2
  f := 1 - deg G μ (I p.1) p.2
  g := 1 - deg G μ (J p.1) p.2
  hw := div_nonneg (mul_nonneg (prod_nonneg fun _ _ => h0 _) (adj_nonneg _ _)) (by norm_num)
  hp := com_nonneg h0 _ _ _ _
  hq := com_nonneg h0 _ _ _ _
  pa := com_le_left h0 _ _ _ _
  pc := com_le_right h0 _ _ _ _
  qb := com_le_left h0 _ _ _ _
  qd := com_le_right h0 _ _ _ _
  hf := sub_nonneg.mpr (h1 _ _)
  hg := sub_nonneg.mpr (h1 _ _)
  left := by rw [(deg_eq p.1 p.2).1]; ring
  right := by rw [(deg_eq p.1 p.2).2]; ring

omit h0 in
theorem sum_conflicts (φ : Fin 6 → (∀ i, V i) → ℝ) :
    ∑ p : Fin 6 × ∀ i, V i, wt μ p.2 * r G (I p.1) (J p.1) p.2 / 4 * φ p.1 p.2 =
      ∑ t, mean μ (fun x => r G (I t) (J t) x * φ t x) / 4 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [mean, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun x _ => by ring
end system
end FourStability
end

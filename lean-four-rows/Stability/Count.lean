import Stability.Edges

/-!
# Four rows, stability: the theorem for a system
-/

noncomputable section
namespace FourStability
open Finset ThreeRows Function
open scoped Classical

set_option linter.unusedSectionVars false

universe u
variable {V : Fin 4 → Type u} [∀ i, Fintype (V i)]
variable (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ)

/-- The connected contribution `c(x)` of a choice, as the remainder of the expansion. -/
def conn (x : ∀ i, V i) : ℝ :=
  ((1 - r G 0 1 x) * (1 - r G 0 2 x) * (1 - r G 0 3 x) * (1 - r G 1 2 x) * (1 - r G 1 3 x) * (1
  - r G 2 3 x) - (1 - (r G 0 1 x + r G 0 2 x + r G 0 3 x + r G 1 2 x + r G 1 3 x + r G 2 3 x) +
  (r G 0 1 x * r G 2 3 x + r G 0 2 x * r G 1 3 x + r G 0 3 x * r G 1 2 x) + (((r G 0 1 x * r G
  0 2 x + r G 0 1 x * r G 1 2 x + r G 0 2 x * r G 1 2 x) + (r G 0 1 x * r G 0 3 x + r G 0 1 x *
  r G 1 3 x + r G 0 3 x * r G 1 3 x) + (r G 0 2 x * r G 0 3 x + r G 0 2 x * r G 2 3 x + r G 0 3
  x * r G 2 3 x) + (r G 1 2 x * r G 1 3 x + r G 1 2 x * r G 2 3 x + r G 1 3 x * r G 2 3 x)) -
  (r G 0 1 x * r G 0 2 x * r G 1 2 x + r G 0 1 x * r G 0 3 x * r G 1 3 x + r G 0 2 x * r G 0 3
  x * r G 2 3 x + r G 1 2 x * r G 1 3 x * r G 2 3 x))))

/-- `1` for a choice without conflicts, otherwise `0`. -/
def free (x : ∀ i, V i) : ℝ :=
  (1 - r G 0 1 x) * (1 - r G 0 2 x) * (1 - r G 0 3 x) * (1 - r G 1 2 x) * (1 - r G 1 3 x) *
    (1 - r G 2 3 x)

/-- Paths with middle edge `t`. -/
def pathP (t : Fin 6) (x : ∀ i, V i) : ℝ :=
  r G (I t) (J t) x * r G (I t) (K t) x * r G (J t) (L t) x +
    r G (I t) (J t) x * r G (I t) (L t) x * r G (J t) (K t) x

/-- Stars with an edge `t`. -/
def starP (t : Fin 6) (x : ∀ i, V i) : ℝ :=
  r G (I t) (J t) x * r G (I t) (K t) x * r G (I t) (L t) x +
    r G (J t) (I t) x * r G (J t) (K t) x * r G (J t) (L t) x

/-- A triangle on the edge `t` and an edge to the fourth label, with weight 1/2, less 1/3 for each
pair of triangles on `t`. -/
def chargeP (t : Fin 6) (x : ∀ i, V i) : ℝ :=
  (r G (I t) (J t) x * r G (I t) (K t) x * r G (J t) (K t) x *
        (r G (I t) (L t) x + r G (J t) (L t) x) +
      r G (I t) (J t) x * r G (I t) (L t) x * r G (J t) (L t) x *
        (r G (I t) (K t) x + r G (J t) (K t) x)) / 2 -
    r G (I t) (J t) x * r G (I t) (K t) x * r G (J t) (K t) x *
      (r G (I t) (L t) x * r G (J t) (L t) x) / 3

variable {G μ}

theorem conn_bound (x : ∀ i, V i) :
    -conn G x ≤ ∑ t, pathP G t x + (∑ t, starP G t x) / 3 - ∑ t, chargeP G t x := by
  have h := tree_cases (r G 0 1 x) (r G 0 2 x) (r G 0 3 x) (r G 1 2 x) (r G 1 3 x) (r G 2 3 x)
    (adj_cases _ _) (adj_cases _ _) (adj_cases _ _) (adj_cases _ _) (adj_cases _ _)
    (adj_cases _ _)
  refine h.trans (le_of_eq ?_)
  simp only [Fin.sum_univ_six, pathP, starP, chargeP, I, J, K, L, Matrix.cons_val,
    r_symm (G := G) 1 0 x, r_symm (G := G) 2 0 x, r_symm (G := G) 3 0 x, r_symm (G := G) 2 1 x,
    r_symm (G := G) 3 1 x, r_symm (G := G) 3 2 x]
  ring

theorem mean_neg (f : (∀ i, V i) → ℝ) : mean μ (fun x => -f x) = -mean μ f := by
  simp only [mean, mul_neg, sum_neg_distrib]

theorem mean_div (c : ℝ) (f : (∀ i, V i) → ℝ) :
    mean μ (fun x => f x / c) = mean μ f / c := by
  have h := mean_mul (μ := μ) c⁻¹ f
  rw [mean_congr (g := fun x => c⁻¹ * f x) fun x => by ring, h]
  ring

theorem sq_eq (t : Fin 6) (x : ∀ i, V i) :
    ∑ m, ld G μ (I t) m x ^ 2 = ld G μ (I t) (J t) x ^ 2 + ld G μ (I t) (K t) x ^ 2 +
      ld G μ (I t) (L t) x ^ 2 ∧
    ∑ m, ld G μ (J t) m x ^ 2 = ld G μ (J t) (I t) x ^ 2 + ld G μ (J t) (K t) x ^ 2 +
      ld G μ (J t) (L t) x ^ 2 := by
  fin_cases t <;> simp [Fin.sum_univ_four, I, J, K, L, ld_self] <;> (try constructor) <;> ring

section system
variable (h0 : ∀ v, 0 ≤ μ v) (h1 : ∀ i x, deg G μ i x ≤ 1) (h2 : ∀ i, rowWeight μ i = 2)

/-- The masses of conflicts between two rows. -/
def links (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ) : Q4.Links :=
  ⟨link G μ 0 1, link G μ 0 2, link G μ 0 3, link G μ 1 2, link G μ 1 3, link G μ 2 3⟩

/-- Sums over the conflicts, defined by the family itself. -/
def sumW := ∑ p : Fin 6 × ∀ i, V i, (conflict (G := G) h0 h1 p).w * (conflict (G := G) h0 h1
  p).wedge
def sumT := (∑ p : Fin 6 × ∀ i, V i, (conflict (G := G) h0 h1 p).w * ((conflict (G := G) h0 h1
  p).p + (conflict (G := G) h0 h1 p).q)) / 3
def sumH := ∑ p : Fin 6 × ∀ i, V i, (conflict (G := G) h0 h1 p).w * (conflict (G := G) h0 h1 p).path
def sumA := (∑ p : Fin 6 × ∀ i, V i, (conflict (G := G) h0 h1 p).w * (conflict (G := G) h0 h1
  p).star) / 3
def sumQ := ∑ p : Fin 6 × ∀ i, V i, (conflict (G := G) h0 h1 p).w * (conflict (G := G) h0 h1 p).prod
def sumD := (∑ p : Fin 6 × ∀ i, V i, (conflict (G := G) h0 h1 p).w * (((conflict (G := G) h0 h1
  p).f + (conflict (G := G) h0 h1 p).g) * ((conflict (G := G) h0 h1 p).p + (conflict (G := G) h0
  h1 p).q))) / 2

include h2

theorem path_sum : sumH h0 h1 = mean μ (fun x => ∑ t, pathP G t x) := by
  rw [mean_sum]
  refine (sum_conflicts (G := G) (μ := μ) fun t x => ld G μ (I t) (K t) x * ld G μ (J t) (L t) x +
    ld G μ (I t) (L t) x * ld G μ (J t) (K t) x).trans (sum_congr rfl fun t _ => ?_)
  obtain ⟨ij, ik, il, jk, jl, kl⟩ := rows t
  have a := path_edge (G := G) h2 ij ik il jk jl kl
  have b := path_edge (G := G) h2 ij il ik jl jk kl.symm
  have e : mean μ (pathP G t) = _ := mean_add _ _
  rw [e]
  simp only [mul_add, mean_add]
  linarith

theorem star_sum : sumA h0 h1 = mean μ (fun x => ∑ t, starP G t x) / 3 := by
  rw [mean_sum]
  refine congrArg (· / 3) ?_
  refine (sum_conflicts (G := G) (μ := μ) fun t x => ld G μ (I t) (K t) x * ld G μ (I t) (L t) x +
    ld G μ (J t) (K t) x * ld G μ (J t) (L t) x).trans (sum_congr rfl fun t _ => ?_)
  obtain ⟨ij, ik, il, jk, jl, kl⟩ := rows t
  have a := star_edge (G := G) h2 ij ik il jk jl kl
  have b := star_edge (G := G) h2 ij.symm jk jl ik il kl
  have c : mean μ (fun x => r G (I t) (J t) x * (ld G μ (J t) (K t) x * ld G μ (J t) (L t) x)) =
      mean μ (fun x => r G (J t) (I t) x * (ld G μ (J t) (K t) x * ld G μ (J t) (L t) x)) :=
    mean_congr fun x => by rw [r_symm]
  have e : mean μ (starP G t) = _ := mean_add _ _
  rw [e]
  simp only [mul_add, mean_add]
  linarith

theorem charge_sum : ∑ p : Fin 6 × ∀ i, V i, (conflict (G := G) h0 h1 p).w * (conflict (G := G) h0
  h1 p).charge = mean μ (fun x => ∑ t, chargeP G t x) := by
  rw [mean_sum]
  refine (sum_conflicts (G := G) (μ := μ) fun t x =>
    (com G μ (I t) (J t) (K t) x * (ld G μ (I t) (L t) x + ld G μ (J t) (L t) x) +
      com G μ (I t) (J t) (L t) x * (ld G μ (I t) (K t) x + ld G μ (J t) (K t) x)) / 2 -
      com G μ (I t) (J t) (K t) x * com G μ (I t) (J t) (L t) x / 3).trans
    (sum_congr rfl fun t _ => ?_)
  obtain ⟨ij, ik, il, jk, jl, kl⟩ := rows t
  have sw : ∀ {i j : Fin 4} (k : Fin 4) (x : ∀ i, V i), com G μ i j k x = com G μ j i k x :=
    fun k x => sum_congr rfl fun v _ => by ring
  have a := ext_edge (G := G) h2 ij ik il jk jl kl
  have b := ext_edge (G := G) h2 ij il ik jl jk kl.symm
  have a' := ext_edge (G := G) h2 ij.symm jk jl ik il kl
  have b' := ext_edge (G := G) h2 ij.symm jl jk il ik kl.symm
  have c := pq_edge (G := G) h2 ij ik il jk jl kl
  have e1 : mean μ (fun x => r G (I t) (J t) x *
      ((com G μ (I t) (J t) (K t) x * (ld G μ (I t) (L t) x + ld G μ (J t) (L t) x) +
      com G μ (I t) (J t) (L t) x * (ld G μ (I t) (K t) x + ld G μ (J t) (K t) x)) / 2 -
      com G μ (I t) (J t) (K t) x * com G μ (I t) (J t) (L t) x / 3)) =
      (mean μ (fun x => r G (I t) (J t) x * (com G μ (I t) (J t) (K t) x * ld G μ (I t) (L t) x)) +
      mean μ (fun x => r G (J t) (I t) x * (com G μ (J t) (I t) (K t) x * ld G μ (J t) (L t) x)) +
      mean μ (fun x => r G (I t) (J t) x * (com G μ (I t) (J t) (L t) x * ld G μ (I t) (K t) x)) +
      mean μ (fun x => r G (J t) (I t) x * (com G μ (J t) (I t) (L t) x * ld G μ (J t) (K t) x))) *
        (1 / 2) - (1 / 3) *
      mean μ (fun x => r G (I t) (J t) x *
        (com G μ (I t) (J t) (K t) x * com G μ (I t) (J t) (L t) x)) := by
    rw [← mean_add, ← mean_add, ← mean_add, mul_comm _ (1 / 2 : ℝ), ← mean_mul, ← mean_mul,
      ← mean_sub]
    refine mean_congr fun x => ?_
    rw [r_symm (J t) (I t), sw (i := J t) (j := I t) (K t), sw (i := J t) (j := I t) (L t)]
    ring
  have e2 : mean μ (chargeP G t) =
      (mean μ (fun x => r G (I t) (J t) x * r G (I t) (K t) x * r G (J t) (K t) x *
        r G (I t) (L t) x) +
      mean μ (fun x => r G (J t) (I t) x * r G (J t) (K t) x * r G (I t) (K t) x *
        r G (J t) (L t) x) +
      mean μ (fun x => r G (I t) (J t) x * r G (I t) (L t) x * r G (J t) (L t) x *
        r G (I t) (K t) x) +
      mean μ (fun x => r G (J t) (I t) x * r G (J t) (L t) x * r G (I t) (L t) x *
        r G (J t) (K t) x)) * (1 / 2) - (1 / 3) *
      mean μ (fun x => r G (I t) (J t) x * r G (I t) (K t) x * r G (J t) (K t) x *
        (r G (I t) (L t) x * r G (J t) (L t) x)) := by
    rw [← mean_add, ← mean_add, ← mean_add, mul_comm _ (1 / 2 : ℝ), ← mean_mul, ← mean_mul,
      ← mean_sub]
    refine mean_congr fun x => ?_
    rw [r_symm (J t) (I t), chargeP]
    ring
  rw [e1, e2, a, b, a', b', c]
  ring

/-- Conflicts seen from both ends: a sum over the ordered pairs of rows. -/
theorem sides (φ : Fin 4 → Fin 4 → (∀ i, V i) → ℝ) (hφ : ∀ i j, i ≠ j → Free j (φ i j)) :
    ∑ t, mean μ (fun x => r G (I t) (J t) x * (φ (I t) (J t) x + φ (J t) (I t) x)) / 4 =
      ∑ i, mean μ (fun x => ∑ j, ld G μ i j x * φ i j x) / 8 := by
  have h : ∀ i j : Fin 4, i ≠ j →
      mean μ (fun x => r G i j x * (φ i j x + φ j i x)) =
        (mean μ (fun x => ld G μ i j x * φ i j x) + mean μ (fun x => ld G μ j i x * φ j i x)) / 2 :=
    fun i j ij => by
      have a := mean_r (G := G) h2 ij (hφ i j ij)
      have b := side_edge (G := G) h2 ij (hφ j i ij.symm)
      simp only [mul_add, mean_add]
      linarith
  have z : ∀ i, mean μ (fun x => ld G μ i i x * φ i i x) = 0 := fun i => by
    simp [ld_self, mean]
  have e : ∀ i, mean μ (fun x => ∑ j, ld G μ i j x * φ i j x) =
      ∑ j, mean μ (fun x => ld G μ i j x * φ i j x) := fun i => mean_sum _ _
  simp only [e]
  simp only [Fin.sum_univ_four, Fin.sum_univ_six, z]
  simp only [I, J, Matrix.cons_val, h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide),
    h 1 2 (by decide), h 1 3 (by decide), h 2 3 (by decide)]
  ring

omit h2 in
theorem free_sq {i k : Fin 4} (h : i ≠ k) : Free k (fun x => ∑ m, ld G μ i m x ^ 2) := fun x v => by
  simp only [free_ld h x v]

theorem wedge_sides : sumW (G := G) h0 h1 =
    ∑ i, mean μ (fun x => ∑ j, ld G μ i j x * ((deg G μ i x - ld G μ i j x) / 2)) / 8 := by
  rw [← sides (G := G) h2 (fun i j x => (deg G μ i x - ld G μ i j x) / 2) fun i j ij x v => by
    simp only [free_deg ij x v, free_ld ij x v]]
  refine Eq.trans (sum_conflicts (G := G) (μ := μ) fun t x => (ld G μ (I t) (K t) x +
    ld G μ (I t) (L t) x + ld G μ (J t) (K t) x + ld G μ (J t) (L t) x) / 2)
    (sum_congr rfl fun t _ => congrArg (· / 4) (mean_congr fun x => ?_))
  rw [(deg_eq t x).1, (deg_eq t x).2]
  ring

theorem star_sides : 3 * sumA (G := G) h0 h1 =
    ∑ i, mean μ (fun x => ∑ j, ld G μ i j x * (((deg G μ i x - ld G μ i j x) ^ 2 -
      (∑ m, ld G μ i m x ^ 2 - ld G μ i j x ^ 2)) / 2)) / 8 := by
  rw [← sides (G := G) h2 (fun i j x => ((deg G μ i x - ld G μ i j x) ^ 2 -
      (∑ m, ld G μ i m x ^ 2 - ld G μ i j x ^ 2)) / 2) fun i j ij x v => by
    simp only [free_deg ij x v, free_ld ij x v]]
  rw [sumA, mul_div_cancel₀ _ (three_ne_zero)]
  refine Eq.trans (sum_conflicts (G := G) (μ := μ) fun t x => ld G μ (I t) (K t) x *
    ld G μ (I t) (L t) x + ld G μ (J t) (K t) x * ld G μ (J t) (L t) x)
    (sum_congr rfl fun t _ => congrArg (· / 4) (mean_congr fun x => ?_))
  rw [(deg_eq t x).1, (deg_eq t x).2, (sq_eq t x).1, (sq_eq t x).2]
  ring

theorem square_sides : ∑ p : Fin 6 × ∀ i, V i,
      (conflict (G := G) h0 h1 p).w * (conflict (G := G) h0 h1 p).squares =
    ∑ i, mean μ (fun x => ∑ j, ld G μ i j x *
      (∑ m, ld G μ i m x ^ 2 - ld G μ i j x ^ 2)) / 8 := by
  rw [← sides (G := G) h2 (fun i j x => ∑ m, ld G μ i m x ^ 2 - ld G μ i j x ^ 2)
    fun i j ij x v => by simp only [free_ld ij x v]]
  refine Eq.trans (sum_conflicts (G := G) (μ := μ) fun t x => ld G μ (I t) (K t) x ^ 2 +
    ld G μ (I t) (L t) x ^ 2 + ld G μ (J t) (K t) x ^ 2 + ld G μ (J t) (L t) x ^ 2)
    (sum_congr rfl fun t _ => congrArg (· / 4) (mean_congr fun x => ?_))
  rw [(sq_eq t x).1, (sq_eq t x).2]
  ring

/-- Lemma 2.2. -/
theorem square_sum : ∑ p : Fin 6 × ∀ i, V i,
      (conflict (G := G) h0 h1 p).w * (conflict (G := G) h0 h1 p).squares ≤
    sumW (G := G) h0 h1 - 3 * sumA (G := G) h0 h1 := by
  rw [square_sides h0 h1 h2, star_sides h0 h1 h2, wedge_sides h0 h1 h2, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sub_div, ← mean_sub]
  refine div_le_div_of_nonneg_right (mean_mono h0 fun x => ?_) (by norm_num)
  have hz := ld_self (G := G) (μ := μ) i x
  have hd := h1 i x
  have n := fun j => ld_nonneg (G := G) h0 i j x
  have key : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c ≤ 1 →
      0 ≤ (1 - (a + b + c)) * (a * b + a * c + b * c) := fun a b c ha hb hc h =>
    mul_nonneg (sub_nonneg.mpr h) (by positivity)
  simp only [deg, Fin.sum_univ_four] at hd ⊢
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hz hd n ⊢ <;>
    rw [hz] at hd ⊢
  · linarith [key _ _ _ (n 1) (n 2) (n 3) (by linarith)]
  · linarith [key _ _ _ (n 0) (n 2) (n 3) (by linarith)]
  · linarith [key _ _ _ (n 0) (n 1) (n 3) (by linarith)]
  · linarith [key _ _ _ (n 0) (n 1) (n 2) (by linarith)]

theorem mass_sum : ∑ p : Fin 6 × ∀ i, V i, (conflict (G := G) h0 h1 p).w = (links G μ).E := by
  have h := sum_conflicts (G := G) (μ := μ) fun _ _ => 1
  simp only [mul_one] at h
  refine Eq.trans h ?_
  simp only [Fin.sum_univ_six, I, J, Matrix.cons_val, links, Q4.Links.E]
  have m : ∀ i j : Fin 4, i ≠ j → mean μ (fun x => r G i j x) = 4 * link G μ i j :=
    fun i j ij => mean_link h2 ij
  rw [m 0 1 (by decide), m 0 2 (by decide), m 0 3 (by decide), m 1 2 (by decide),
    m 1 3 (by decide), m 2 3 (by decide)]
  ring

theorem rect_sum : ∑ p : Fin 6 × ∀ i, V i, (conflict (G := G) h0 h1 p).w *
      ((conflict (G := G) h0 h1 p).α * (conflict (G := G) h0 h1 p).β) ≤ (links G μ).edgeSq := by
  refine le_of_eq_of_le (sum_conflicts (G := G) (μ := μ) fun t x =>
    ld G μ (I t) (J t) x * ld G μ (J t) (I t) x) ?_
  have m : ∀ i j : Fin 4, i ≠ j →
      mean μ (fun x => r G i j x * (ld G μ i j x * ld G μ j i x)) / 4 ≤ link G μ i j ^ 2 :=
    fun i j ij => by
      have a : mean μ (fun x => r G i j x * (ld G μ i j x * ld G μ j i x)) ≤
          mean μ (fun x => ld G μ i j x * ld G μ j i x) := mean_mono h0 fun x =>
        mul_le_of_le_one_left (mul_nonneg (ld_nonneg h0 _ _ _) (ld_nonneg h0 _ _ _)) (adj_le _ _)
      have b := mean_ld (G := G) h2 i j (free_ld (G := G) (μ := μ) (j := i) ij.symm)
      have c := mean_load (G := G) h2 (i := j) (j := i)
      rw [link_symm j i] at c
      change mean μ (fun x => ld G μ i j x * ld G μ j i x) = _ * mean μ (ld G μ j i) / 2 at b
      rw [c] at b
      linarith
  simp only [Fin.sum_univ_six, I, J, Matrix.cons_val, links, Q4.Links.edgeSq]
  linarith [m 0 1 (by decide), m 0 2 (by decide), m 0 3 (by decide), m 1 2 (by decide),
    m 1 3 (by decide), m 2 3 (by decide)]

theorem mean_deg (i : Fin 4) : mean μ (deg G μ i) = 8 * ∑ j, link G μ i j := by
  change mean μ (fun x => ∑ j, ld G μ i j x) = _
  rw [mean_sum, mul_sum]
  exact sum_congr rfl fun j _ => mean_load h2

omit h2 in
theorem link_self (i : Fin 4) : link G μ i i = 0 := by simp [link, adj]

theorem cauchy_sum : ∑ p : Fin 6 × ∀ i, V i, (conflict (G := G) h0 h1 p).w *
      ((conflict (G := G) h0 h1 p).f + (conflict (G := G) h0 h1 p).g) ≤
    2 * (links G μ).Δ - (links G μ).rowSq / 2 := by
  refine le_of_eq_of_le ((sum_conflicts (G := G) (μ := μ) fun t x =>
    (1 - deg G μ (I t) x) + (1 - deg G μ (J t) x)).trans
    (sides (G := G) h2 (fun i _ x => 1 - deg G μ i x) fun i j ij x v => by
      simp only [free_deg ij x v])) ?_
  have m : ∀ i, mean μ (fun x => ∑ j, ld G μ i j x * (1 - deg G μ i x)) / 8 ≤
      (2 - ∑ j, link G μ i j) - (2 - ∑ j, link G μ i j) ^ 2 / 2 := fun i => by
    set δ := 2 - ∑ j, link G μ i j with hδ
    have a : mean μ (fun x => ∑ j, ld G μ i j x * (1 - deg G μ i x)) ≤
        mean μ (fun x => (1 - δ + δ ^ 2 / 4) + (δ - 1) * deg G μ i x) := mean_mono h0 fun x => by
      rw [← sum_mul]
      change deg G μ i x * _ ≤ _
      linarith [sq_nonneg (1 - deg G μ i x - δ / 2)]
    rw [mean_add, mean_const h2, mean_mul] at a
    change _ ≤ _ + _ * mean μ (deg G μ i) at a
    rw [mean_deg h2] at a
    have e : ∑ j, link G μ i j = 2 - δ := by linarith
    rw [e] at a
    linarith
  refine (sum_le_sum fun i _ => m i).trans (le_of_eq ?_)
  simp only [Fin.sum_univ_four, link_self, links, Q4.Links.Δ, Q4.Links.E, Q4.Links.rowSq,
    Q4.Links.δ₁, Q4.Links.δ₂, Q4.Links.δ₃, Q4.Links.δ₄, link_symm (G := G) (μ := μ) 1 0,
    link_symm (G := G) (μ := μ) 2 0, link_symm (G := G) (μ := μ) 3 0,
    link_symm (G := G) (μ := μ) 2 1, link_symm (G := G) (μ := μ) 3 1,
    link_symm (G := G) (μ := μ) 3 2]
  ring
end system
end FourStability
end

import FourRows.Bound
import FourRows.Classes

/-!
# The case of equality

* `ConflictGraph.sum_prob_mul_c_eq`: if the bound is attained, every label of positive weight is in
  conflict with weight `1 / 4` in each other row. One block of the certificate is the square of the
  deviation from `1 / 4`.
* `ConflictGraph.c_trans`: then conflict is transitive between different rows. Otherwise the union
  of two neighbourhoods has weight more than `1`.
* `eq_three_div_iff`, `count_eq_iff`: the bound is attained exactly for four equal classes.
-/

open Finset

namespace FourRows

namespace ConflictGraph

variable {V : Type*} [Fintype V] (G : ConflictGraph V)

/-- The expectation of a product of functions of two different labels. -/
lemma sum_partProb_mul_mul (π : Equiv.Perm (Fin 4)) {q q' : Part} (hq : q ≠ q') (u u' : V → ℝ) :
    ∑ a, G.partProb π a * (u (a q) * u' (a q')) =
      (∑ v, G.prob (π q.1) v * u v) * ∑ v, G.prob (π q'.1) v * u' v := by
  classical
  have h := prod_univ_sum (fun _ : Part ↦ (univ : Finset V)) fun k v ↦
    G.prob (π k.1) v * ((if k = q then u v else 1) * if k = q' then u' v else 1)
  rw [Fintype.piFinset_univ, prod_eq_mul q q' hq
    (fun k _ hk ↦ by simp [hk.1, hk.2, sum_prob]) (by simp) (by simp)] at h
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, hq, hq.symm, ite_false,
    one_mul, mul_one] at h
  exact h.symm

/-- The mean of `massPoly` over part `1` measures the deviation from `1 / 4` in three rows. -/
lemma partMean_massPoly (π : Equiv.Perm (Fin 4)) (a : Part → V) :
    G.partMean π a (eval G massPoly) =
      16 * ((∑ t, G.prob (π 1) t * G.c (a (0, 0)) t - 1 / 4) ^ 2 +
        (∑ t, G.prob (π 2) t * G.c (a (0, 0)) t - 1 / 4) ^ 2 +
        (∑ t, G.prob (π 3) t * G.c (a (0, 0)) t - 1 / 4) ^ 2) := by
  have single (r : Fin 4) := G.sum_partProb_mul π (r, 0) fun t ↦ G.c (a (0, 0)) t
  have double (r : Fin 4) := G.sum_partProb_mul_mul π (q := (r, 0)) (q' := (r, 1)) (by simp)
    (fun t ↦ G.c (a (0, 0)) t) fun t ↦ G.c (a (0, 0)) t
  have value (b : Part → V) : G.partProb π b * eval G massPoly (join a b b) =
      16 * (G.partProb π b * (G.c (a (0, 0)) (b (1, 0)) * G.c (a (0, 0)) (b (1, 1)))) -
      8 * (G.partProb π b * G.c (a (0, 0)) (b (1, 0))) +
      (16 * (G.partProb π b * (G.c (a (0, 0)) (b (2, 0)) * G.c (a (0, 0)) (b (2, 1)))) -
      8 * (G.partProb π b * G.c (a (0, 0)) (b (2, 0)))) +
      (16 * (G.partProb π b * (G.c (a (0, 0)) (b (3, 0)) * G.c (a (0, 0)) (b (3, 1)))) -
      8 * (G.partProb π b * G.c (a (0, 0)) (b (3, 0)))) + 3 * G.partProb π b := by
    have e0 : join a b b (place 0) = a (0, 0) := rfl
    have e10 : join a b b (place 10) = b (1, 0) := rfl
    have e11 : join a b b (place 11) = b (1, 1) := rfl
    have e12 : join a b b (place 12) = b (2, 0) := rfl
    have e13 : join a b b (place 13) = b (2, 1) := rfl
    have e14 : join a b b (place 14) = b (3, 0) := rfl
    have e15 : join a b b (place 15) = b (3, 1) := rfl
    simp only [eval, massPoly, pairProd, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.prod_cons, List.prod_nil, e0, e10, e11, e12, e13, e14, e15]
    push_cast
    ring
  unfold partMean
  simp only [value, sum_add_distrib, sum_sub_distrib, ← mul_sum, single, double, sum_partProb]
  ring

/-- **Equality forces equal conflict masses.** -/
theorem sum_prob_mul_c_eq (eq : G.mean (eval G goalPoly) = 3 / 32 * G.mean fun _ ↦ 1) {v : V}
    (hv : 0 < G.weight v) {r : Fin 4} (hr : r ≠ G.row v) :
    ∑ t, G.prob r t * G.c v t = 1 / 4 := by
  have mem : block3 ∈ certificate.blocks := by
    change block3 ∈ [block0, block1, block2, block3]
    simp
  have zero := Certificate.mean_block_eq_zero G certificate_valid eq mem
  rw [Block.mean_eq G (Certificate.block_valid certificate_valid _ mem)] at zero
  let D (π : Equiv.Perm (Fin 4)) (x : V) : ℝ :=
    16 * ((∑ t, G.prob (π 1) t * G.c x t - 1 / 4) ^ 2 +
      (∑ t, G.prob (π 2) t * G.c x t - 1 / 4) ^ 2 + (∑ t, G.prob (π 3) t * G.c x t - 1 / 4) ^ 2)
  have value (π : Equiv.Perm (Fin 4)) (a : Part → V) :
      eval G (Poly.pattern block3.base block3.avoid) (join a a a) *
        ∑ i ∈ range block3.funs.length, ∑ j ∈ range (i + 1), (entry block3.form i j : ℝ) *
          (G.partMean π a (eval G (block3.fn i)) * G.partMean π a (eval G (block3.fn j))) =
      (entry block3.form 0 0 : ℝ) * D π (a (0, 0)) ^ 2 := by
    have e1 : eval G (Poly.pattern block3.base block3.avoid) (join a a a) = 1 := by
      rw [Poly.eval_pattern]
      simp [block3, pairProd]
    have e2 : block3.funs.length = 1 := rfl
    have e3 : block3.fn 0 = massPoly := rfl
    rw [e1, e2, sum_range_one, sum_range_one, e3, partMean_massPoly]
    ring
  simp only [value] at zero
  have pos : (0 : ℝ) < entry block3.form 0 0 := by
    have : 0 < entry block3.form 0 0 := by decide
    exact_mod_cast this
  have term (π : Equiv.Perm (Fin 4)) (a : Part → V) :
      0 ≤ G.partProb π a * ((entry block3.form 0 0 : ℝ) * D π (a (0, 0)) ^ 2) :=
    mul_nonneg (G.partProb_nonneg π a) (mul_nonneg pos.le (sq_nonneg _))
  let π : Equiv.Perm (Fin 4) := Equiv.swap 0 (G.row v)
  have hπ : π 0 = G.row v := Equiv.swap_apply_left _ _
  have h1 := (sum_eq_zero_iff_of_nonneg fun π _ ↦ sum_nonneg fun a _ ↦ term π a).mp zero π
    (mem_univ _)
  rw [G.sum_partProb_mul π (0, 0) fun x ↦ (entry block3.form 0 0 : ℝ) * D π x ^ 2] at h1
  have h2 := (sum_eq_zero_iff_of_nonneg fun x _ ↦
    mul_nonneg (G.prob_nonneg _ _) (mul_nonneg pos.le (sq_nonneg _))).mp h1 v (mem_univ _)
  have h3 : D π v = 0 := by
    have hp : G.prob (π 0) v = G.weight v := by rw [hπ]; simp [prob]
    rw [hp] at h2
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hv.ne')).resolve_left pos.ne')
  have h4 : ∀ s : Fin 4, s ≠ 0 → ∑ t, G.prob (π s) t * G.c v t = 1 / 4 := by
    simp only [D] at h3
    have n1 := sq_nonneg (∑ t, G.prob (π 1) t * G.c v t - 1 / 4)
    have n2 := sq_nonneg (∑ t, G.prob (π 2) t * G.c v t - 1 / 4)
    have n3 := sq_nonneg (∑ t, G.prob (π 3) t * G.c v t - 1 / 4)
    have sq (x : ℝ) (h : (x - 1 / 4) ^ 2 ≤ 0) : x = 1 / 4 :=
      sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h (sq_nonneg _)))
    intro s hs
    fin_cases s
    · exact absurd rfl hs
    · exact sq (∑ t, G.prob (π 1) t * G.c v t) (by linarith)
    · exact sq (∑ t, G.prob (π 2) t * G.c v t) (by linarith)
    · exact sq (∑ t, G.prob (π 3) t * G.c v t) (by linarith)
  have := h4 (π.symm r) fun h ↦ hr (by rw [← hπ, ← h, Equiv.apply_symm_apply])
  rwa [Equiv.apply_symm_apply] at this

/-- **Equal conflict masses and the union condition force transitivity.** -/
theorem c_trans (inside : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (mass : ∀ v, 0 < G.weight v → ∀ r, r ≠ G.row v → ∑ t, G.prob r t * G.c v t = 1 / 4)
    {x y z : V} (hx : 0 < G.weight x) (hy : 0 < G.weight y) (hz : 0 < G.weight z)
    (hxy : G.c x y = 1) (hyz : G.c y z = 1) (hxz : G.row x ≠ G.row z) : G.c x z = 1 := by
  classical
  refine (G.c_eq x z).resolve_left fun h0 ↦ ?_
  have union := G.union_le x y hxy
  have hrow : G.row x ≠ G.row y := fun h ↦ by simp [inside x y h] at hxy
  have m1 : ∑ t, G.weight t * G.c x t = 3 / 4 := by
    have h (r : Fin 4) : ∑ t, G.prob r t * G.c x t = if r = G.row x then 0 else 1 / 4 := by
      split_ifs with hr
      · refine sum_eq_zero fun t _ ↦ ?_
        by_cases ht : G.row t = r
        · rw [inside x t (by rw [ht, hr]), mul_zero]
        · simp [prob, ht]
      · exact mass x hx r hr
    calc _ = ∑ r, ∑ t, G.prob r t * G.c x t := by
          rw [sum_comm]
          refine sum_congr rfl fun t _ ↦ ?_
          rw [← sum_mul]
          congr 1
          exact (G.sum_prob_perm 1 t).symm
      _ = 3 / 4 := by
          simp only [h]
          generalize G.row x = i
          fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num
  have m2 := mass y hy _ hrow
  have m3 : ∑ t, (if t = z then G.weight z else 0) = G.weight z := by simp
  have le : ∑ t, (G.weight t * G.c x t + G.prob (G.row x) t * G.c y t +
      if t = z then G.weight z else 0) ≤ 1 := by
    refine (sum_le_sum fun t _ ↦ ?_).trans union
    have hw := G.weight_nonneg t
    by_cases ht : t = z
    · subst ht
      simp [h0, hyz, prob, hxz.symm]
    · by_cases hr : G.row t = G.row x
      · simp [prob, hr, inside x t hr.symm, ht]
      · have := mul_nonneg hw (mul_nonneg (G.c_nonneg y t) (sub_nonneg.mpr (G.c_le_one x t)))
        simp only [prob, hr, ht, ite_false, zero_mul, add_zero]
        linarith
  rw [sum_add_distrib, sum_add_distrib, m1, m2, m3] at le
  linarith

end ConflictGraph

variable {L : Fin 4 → Type*} [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ}

open scoped Classical in
/-- **The case of equality** for four rows with weights. -/
theorem of_eq_three_div (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
    {H : SimpleGraph (Σ i, L i)} (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x ≤ 1)
    (eq : ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩,
      ∏ i, w ⟨i, x i⟩ = 3 / 32) :
    (∀ i j, i ≠ j → ∀ a, 0 < w ⟨i, a⟩ → ∑ b with H.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩ = 1 / 4) ∧
    ∀ x : ∀ i, L i, (∀ i, 0 < w ⟨i, x i⟩) → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      H.Adj ⟨i, x i⟩ ⟨j, x j⟩ → H.Adj ⟨i, x i⟩ ⟨k, x k⟩ → H.Adj ⟨j, x j⟩ ⟨k, x k⟩ := by
  let G := ofSimpleGraph nonneg total union
  have mass (v) (hv : 0 < G.weight v) (r : Fin 4) (hr : r ≠ G.row v) :
      ∑ t, G.prob r t * G.c v t = 1 / 4 :=
    G.sum_prob_mul_c_eq (by rw [mean_goalPoly, mean_one, eq]; norm_num) hv hr
  have hc (u v : Σ i, L i) : G.c u v = if v.1 ≠ u.1 ∧ H.Adj u v then 1 else 0 := rfl
  constructor
  · intro i j hij a ha
    have h := mass ⟨i, a⟩ ha j hij.symm
    rw [Fintype.sum_sigma, Fintype.sum_eq_single j fun k hk ↦ by
      refine sum_eq_zero fun t _ ↦ ?_
      have : G.prob j ⟨k, t⟩ = 0 := ite_eq_right hk
      rw [this, zero_mul]] at h
    rw [← h, sum_filter]
    refine sum_congr rfl fun b _ ↦ ?_
    have : G.prob j ⟨j, b⟩ = w ⟨j, b⟩ := ite_eq_left rfl
    rw [this, hc]
    simp [hij.symm]
  · intro x hx i j k hij hik hjk h1 h2
    have := G.c_trans (fun u v h ↦ ite_eq_right fun h' ↦ h'.1 h.symm) mass (x := ⟨j, x j⟩)
      (y := ⟨i, x i⟩) (z := ⟨k, x k⟩) (hx j) (hx i) (hx k) (ite_eq_left ⟨hij, h1.symm⟩)
      (ite_eq_left ⟨hik.symm, h2⟩) hjk
    by_contra h
    rw [hc, ite_eq_right fun h' ↦ h h'.2] at this
    exact zero_ne_one this

open scoped Classical in
/-- **The bound is attained exactly for four equal classes.** -/
theorem eq_three_div_iff (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
    {H : SimpleGraph (Σ i, L i)} (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x ≤ 1) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 3 / 32 ↔
    (∀ i j, i ≠ j → ∀ a, 0 < w ⟨i, a⟩ → ∑ b with H.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩ = 1 / 4) ∧
    ∀ x : ∀ i, L i, (∀ i, 0 < w ⟨i, x i⟩) → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      H.Adj ⟨i, x i⟩ ⟨j, x j⟩ → H.Adj ⟨i, x i⟩ ⟨k, x k⟩ → H.Adj ⟨j, x j⟩ ⟨k, x k⟩ := by
  refine ⟨of_eq_three_div nonneg total union, fun h ↦ ?_⟩
  rw [sum_eq_prod_of_classes nonneg total h.1 h.2]
  norm_num [prod_range_succ]

omit [∀ i, Fintype (L i)] in
/-- **The case of equality for counts.** -/
theorem count_eq_iff [∀ i, Finite (L i)] {r : ℕ} (hr : 0 < r) (size : ∀ i, Nat.card (L i) = r)
    (H : SimpleGraph (Σ i, L i)) (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      {x | (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x)}.ncard ≤ r) :
    32 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard = 3 * r ^ 4 ↔
    (∀ i j, i ≠ j → ∀ a, 4 * {b | H.Adj ⟨i, a⟩ ⟨j, b⟩}.ncard = r) ∧
    ∀ x : ∀ i, L i, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      H.Adj ⟨i, x i⟩ ⟨j, x j⟩ → H.Adj ⟨i, x i⟩ ⟨k, x k⟩ → H.Adj ⟨j, x j⟩ ⟨k, x k⟩ := by
  classical
  have (i : Fin 4) : Fintype (L i) := Fintype.ofFinite _
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr'' : (0 : ℝ) < 1 / r := by positivity
  have main := eq_three_div_iff (w := fun _ : Σ i, L i ↦ (1 / r : ℝ)) (fun _ ↦ hr''.le)
    (fun i ↦ by
      rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, size, nsmul_eq_mul]
      field_simp) (H := H) fun u v huv h ↦ by
      have := union u v huv h
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
      rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one hr']
      exact_mod_cast this
  have hm := mass_uniform_iff (L := L) hr (n := 4) (by norm_num) H
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at hm
  rw [sum_uniform, hm, div_eq_div_iff (by positivity) (by norm_num)] at main
  simp only [hr'', forall_const] at main
  rw [← main]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    linarith
  · have : (32 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard : ℝ) =
        3 * r ^ 4 := by linarith
    exact_mod_cast this

end FourRows

module

public import Rows.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The case of equality

* `ConflictGraph.mul_deviation_le_total`: one block of the certificate is the square of the
  deviation of the conflict masses from `1 / n`.
* `ConflictGraph.sum_prob_mul_c_eq`: if the mean of this block is zero, every label of positive
  weight is in conflict with weight `1 / n` in each other row.
* `ConflictGraph.c_trans`: under the union condition, conflict is then transitive between
  different rows. Otherwise the union of two neighbourhoods has weight more than `1`.
* `classes_of_eq`: the same for a graph on the labels, if the bound is attained.
* `count_eq_iff`: the case of equality for counts, from the case of equality for weights.
-/

@[expose] public section

open Finset

namespace Rows

namespace ConflictGraph

section

variable {n : ℕ} {V : Type*} [Fintype V] (G : ConflictGraph n V)

/-- The expectation of a product of functions of two different labels. -/
lemma sum_partProb_mul_mul (π : Equiv.Perm (Fin n)) {q q' : Part n} (hq : q ≠ q') (u u' : V → ℝ) :
    ∑ a, G.partProb π a * (u (a q) * u' (a q')) =
      (∑ v, G.prob (π q.1) v * u v) * ∑ v, G.prob (π q'.1) v * u' v := by
  classical
  have h := prod_univ_sum (fun _ : Part n ↦ (univ : Finset V)) fun k v ↦
    G.prob (π k.1) v * ((if k = q then u v else 1) * if k = q' then u' v else 1)
  rw [Fintype.piFinset_univ, prod_eq_mul q q' hq
    (fun k _ hk ↦ by simp [hk.1, hk.2, sum_prob]) (by simp) (by simp)] at h
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, hq, hq.symm, ite_false,
    one_mul, mul_one] at h
  exact h.symm

/-- **Equal conflict masses and the union condition force transitivity.** -/
theorem c_trans [NeZero n] (union : G.Union) (inside : ∀ u v, G.row u = G.row v → G.c u v = 0)
    (mass : ∀ v, 0 < G.weight v → ∀ r, r ≠ G.row v → ∑ t, G.prob r t * G.c v t = 1 / n)
    {x y z : V} (hx : 0 < G.weight x) (hy : 0 < G.weight y) (hz : 0 < G.weight z)
    (hxy : G.c x y = 1) (hyz : G.c y z = 1) (hxz : G.row x ≠ G.row z) : G.c x z = 1 := by
  classical
  refine (G.c_eq x z).resolve_left fun h0 ↦ ?_
  have union := union x y hxy
  have hrow : G.row x ≠ G.row y := fun h ↦ by simp [inside x y h] at hxy
  have m1 : ∑ t, G.weight t * G.c x t = 1 - 1 / n := by
    have h (r : Fin n) : ∑ t, G.prob r t * G.c x t = if r = G.row x then 0 else (1 / n : ℝ) := by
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
      _ = 1 - 1 / n := by
          have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
          simp only [h]
          rw [← sum_erase_add _ _ (mem_univ (G.row x)), ite_eq_left rfl, add_zero,
            sum_congr rfl fun r hr ↦ ite_eq_right (ne_of_mem_erase hr), sum_const,
            card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pred (NeZero.pos n)]
          field_simp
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

end

section

variable {m : ℕ} {V : Type*} [Fintype V] (G : ConflictGraph (m + 1) V)

/-- The sum of the squared deviations of the conflict masses of `x` from `1 / n` in the rows
without the first. -/
noncomputable def deviation (π : Equiv.Perm (Fin (m + 1))) (x : V) : ℝ :=
  ∑ r : Fin m, (∑ t, G.prob (π r.succ) t * G.c x t - 1 / (m + 1 : ℕ)) ^ 2

lemma deviation_nonneg (π : Equiv.Perm (Fin (m + 1))) (x : V) : 0 ≤ G.deviation π x :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The mean of `massOf` over part `1` measures the deviation from `1 / n`. -/
lemma partMean_massOf (π : Equiv.Perm (Fin (m + 1))) (a : Part (m + 1) → V) {p : ℕ}
    (hp : p < 2 * (m + 1)) : G.partMean π a (eval G (massOf (m + 1) p)) =
      (m + 1 : ℕ) ^ 2 * G.deviation π (a (place p).2) := by
  have h0 : (place p : Place (m + 1)).1 = 0 := Fin.val_eq_zero_iff.mp
    (Nat.lt_one_iff.mp (place_fst (by omega) (by norm_num)))
  set x := a (place p).2 with hx
  have ex (b : Part (m + 1) → V) : join a b b (place p) = x := by simp [join, h0, hx]
  have single (r : Fin m) := G.sum_partProb_mul π (r.succ, 0) fun t ↦ G.c x t
  have double (r : Fin m) := G.sum_partProb_mul_mul π (q := (r.succ, 0)) (q' := (r.succ, 1))
    (by simp) (fun t ↦ G.c x t) fun t ↦ G.c x t
  have e (b : Part (m + 1) → V) (r : Fin m) (i : Fin 2) :
      join a b b (place (2 * (m + 1) + 2 * (1 + r) + i)) = b (r.succ, i) := by
    have : place (2 * (m + 1) + 2 * (1 + r) + i) = ((1, r.succ, i) : Place (m + 1)) := by
      rw [← place_placeNum (1, r.succ, i)]
      congr 1
      simp [placeNum]
      ring
    rw [this]
    rfl
  have value (b : Part (m + 1) → V) : eval G (massOf (m + 1) p) (join a b b) =
      ∑ r : Fin m, ((m + 1 : ℕ) ^ 2 * (G.c x (b (r.succ, 0)) * G.c x (b (r.succ, 1))) -
        2 * (m + 1 : ℕ) * G.c x (b (r.succ, 0)) + 1) := by
    rw [massOf, Nat.add_sub_cancel, Poly.eval_append, Poly.eval_flatMap, sum_map_range',
      sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun r _ ↦ ?_
      have h0 := e b r 0
      have h1 := e b r 1
      rw [Fin.val_zero, add_zero] at h0
      rw [Fin.val_one] at h1
      simp only [eval, pairProd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.prod_cons, List.prod_nil, ex, h0, h1]
      push_cast
      ring
    · simp [eval, pairProd]
  simp only [partMean, value, deviation, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  have split (b : Part (m + 1) → V) : G.partProb π b *
      ((m + 1 : ℕ) ^ 2 * (G.c x (b (r.succ, 0)) * G.c x (b (r.succ, 1))) -
        2 * (m + 1 : ℕ) * G.c x (b (r.succ, 0)) + 1) =
      (m + 1 : ℕ) ^ 2 * (G.partProb π b * (G.c x (b (r.succ, 0)) * G.c x (b (r.succ, 1)))) -
        2 * (m + 1 : ℕ) * (G.partProb π b * G.c x (b (r.succ, 0))) + G.partProb π b := by ring
  simp only [split]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, single, double, sum_partProb]
  have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma partMean_massPoly (π : Equiv.Perm (Fin (m + 1))) (a : Part (m + 1) → V) {k : ℕ}
    (hk : k ≤ 2) : G.partMean π a (eval G (massPoly (m + 1) k)) =
      (m + 1 : ℕ) ^ 2 * ∑ p : Fin k, G.deviation π (a (0, p.castLE hk)) := by
  have sum_eq : G.partMean π a (eval G (massPoly (m + 1) k)) =
      ∑ p : Fin k, G.partMean π a (eval G (massOf (m + 1) p)) := by
    simp only [partMean, massPoly, Poly.eval_flatMap, sum_map_range', zero_add, mul_sum]
    exact sum_comm
  rw [sum_eq, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  have hp : (place p : Place (m + 1)) = (0, 0, p.castLE hk) := by
    rw [← place_placeNum (0, 0, p.castLE hk)]
    simp [placeNum]
  rw [G.partMean_massOf π a (by omega), hp]

/-- The block `massPoly` is at least a multiple of the mean of the squared deviation. -/
theorem mul_deviation_le_total {b : Block (m + 1)} (hb : b.valid = true) {k : ℕ} (hk : k ≤ 2)
    (base : b.base = []) (avoid : b.avoid = []) (funs : b.funs = [massPoly (m + 1) k])
    (pos : 0 ≤ entry b.form 0 0) :
    entry b.form 0 0 * (m + 1 : ℕ) ^ 4 * k *
      ∑ π, ∑ x, G.prob (π 0) x * G.deviation π x ^ 2 ≤ b.total G := by
  have pos : (0 : ℝ) ≤ entry b.form 0 0 := by exact_mod_cast pos
  let K : ℝ := entry b.form 0 0 * (m + 1 : ℕ) ^ 4
  have e2 : b.funs.length = 1 := by rw [funs]; rfl
  have e3 : b.fn 0 = massPoly (m + 1) k := by rw [Block.fn, funs]; rfl
  rw [Block.total_eq G hb, mul_sum]
  refine sum_le_sum fun π _ ↦ ?_
  have single (p : Fin k) :=
    G.sum_partProb_mul π (0, p.castLE hk) fun x ↦ K * G.deviation π x ^ 2
  calc _ = ∑ p : Fin k, ∑ a, G.partProb π a * (K * G.deviation π (a (0, p.castLE hk)) ^ 2) := by
        simp only [single]
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum, mul_sum]
        exact sum_congr rfl fun x _ ↦ by simp only [K]; ring
    _ = ∑ a, G.partProb π a * (K * ∑ p : Fin k, G.deviation π (a (0, p.castLE hk)) ^ 2) := by
        rw [sum_comm]
        simp only [mul_sum]
    _ ≤ _ := sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (G.partProb_nonneg π a)
  have e1 : eval G (Poly.pattern b.base b.avoid) (join a a a) = 1 := by
    rw [Poly.eval_pattern, base, avoid]
    simp [pairProd]
  rw [e1, e2, sum_range_one, sum_range_one, e3, one_mul, G.partMean_massPoly π a hk]
  refine (mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg fun p _ ↦
    G.deviation_nonneg π (a (0, p.castLE hk))) (mul_nonneg pos (by positivity))).trans_eq ?_
  ring

/-- **Equality forces equal conflict masses.** -/
theorem sum_prob_mul_c_eq {b : Block (m + 1)} (hb : b.valid = true) (zero : b.total G = 0) {k : ℕ}
    (hk : 0 < k) (hk' : k ≤ 2) (base : b.base = []) (avoid : b.avoid = [])
    (funs : b.funs = [massPoly (m + 1) k]) (pos : 0 < entry b.form 0 0) {v : V}
    (hv : 0 < G.weight v) {r : Fin (m + 1)} (hr : r ≠ G.row v) :
    ∑ t, G.prob r t * G.c v t = 1 / (m + 1 : ℕ) := by
  have pos' : (0 : ℝ) < entry b.form 0 0 := by exact_mod_cast pos
  have nonneg (π : Equiv.Perm (Fin (m + 1))) (x : V) :
      0 ≤ G.prob (π 0) x * G.deviation π x ^ 2 := mul_nonneg (G.prob_nonneg _ _) (sq_nonneg _)
  have zero' : ∑ π, ∑ x, G.prob (π 0) x * G.deviation π x ^ 2 = 0 := by
    refine le_antisymm (le_of_mul_le_mul_left ?_
      (by positivity : (0 : ℝ) < entry b.form 0 0 * (m + 1 : ℕ) ^ 4 * k))
      (sum_nonneg fun π _ ↦ sum_nonneg fun x _ ↦ nonneg π x)
    rw [mul_zero, ← zero]
    exact G.mul_deviation_le_total hb hk' base avoid funs pos.le
  let π : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 (G.row v)
  have hπ : π 0 = G.row v := Equiv.swap_apply_left _ _
  have h1 := (sum_eq_zero_iff_of_nonneg fun π _ ↦ sum_nonneg fun x _ ↦ nonneg π x).mp zero' π
    (mem_univ _)
  have h2 := (sum_eq_zero_iff_of_nonneg fun x _ ↦ nonneg π x).mp h1 v (mem_univ _)
  have h3 : G.deviation π v = 0 := by
    have hp : G.prob (π 0) v = G.weight v := by rw [hπ]; simp [prob]
    rw [hp] at h2
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h2).resolve_left hv.ne')
  obtain ⟨s, hs⟩ := Fin.exists_succ_eq.mpr
    (show π.symm r ≠ 0 from fun h ↦ hr (by rw [← hπ, ← h, Equiv.apply_symm_apply]))
  have := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h3 s (mem_univ _)
  rw [hs, Equiv.apply_symm_apply] at this
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

end

end ConflictGraph

variable {n : ℕ} [NeZero n] {L : Fin n → Type*}

section

variable [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ}

open scoped Classical in
/-- Equal conflict masses and transitivity, for a graph on the labels. -/
theorem classes_of_mass (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
    {H : SimpleGraph (Σ i, L i)} (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x ≤ 1)
    (mass : ∀ v, 0 < w v → ∀ r, r ≠ v.1 → ∑ t, (ofSimpleGraph nonneg total H).prob r t *
      (ofSimpleGraph nonneg total H).c v t = 1 / n) :
    (∀ i j, i ≠ j → ∀ a, 0 < w ⟨i, a⟩ → ∑ b with H.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩ = 1 / n) ∧
    ∀ x : ∀ i, L i, (∀ i, 0 < w ⟨i, x i⟩) → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      H.Adj ⟨i, x i⟩ ⟨j, x j⟩ → H.Adj ⟨i, x i⟩ ⟨k, x k⟩ → H.Adj ⟨j, x j⟩ ⟨k, x k⟩ := by
  have hG := ofSimpleGraph_union nonneg total union
  set G := ofSimpleGraph nonneg total H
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
    have := G.c_trans hG (fun u v h ↦ ite_eq_right fun h' ↦ h'.1 h.symm) mass (x := ⟨j, x j⟩)
      (y := ⟨i, x i⟩) (z := ⟨k, x k⟩) (hx j) (hx i) (hx k) (ite_eq_left ⟨hij, h1.symm⟩)
      (ite_eq_left ⟨hik.symm, h2⟩) hjk
    by_contra h
    rw [hc, ite_eq_right fun h' ↦ h h'.2] at this
    exact zero_ne_one this

open scoped Classical in
/-- **The case of equality** for rows with weights. -/
theorem classes_of_eq {a b : ℕ} (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
    {H : SimpleGraph (Σ i, L i)} (union : ∀ u v, u.1 ≠ v.1 → H.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ H.Adj u x) ∨ (x.1 ≠ v.1 ∧ H.Adj v x), w x ≤ 1)
    (mass : ∀ G : ConflictGraph n (Σ i, L i), G.Union →
      G.mean (eval G (goalPoly n)) = a / b * G.mean (fun _ ↦ 1) → ∀ v, 0 < G.weight v →
        ∀ r, r ≠ G.row v → ∑ t, G.prob r t * G.c v t = 1 / n)
    (eq : ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩,
      ∏ i, w ⟨i, x i⟩ = a / b) :
    (∀ i j, i ≠ j → ∀ a, 0 < w ⟨i, a⟩ → ∑ b with H.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩ = 1 / n) ∧
    ∀ x : ∀ i, L i, (∀ i, 0 < w ⟨i, x i⟩) → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      H.Adj ⟨i, x i⟩ ⟨j, x j⟩ → H.Adj ⟨i, x i⟩ ⟨k, x k⟩ → H.Adj ⟨j, x j⟩ ⟨k, x k⟩ :=
  classes_of_mass nonneg total union (mass _ (ofSimpleGraph_union nonneg total union) (by
    rw [mean_goalPoly nonneg total, ConflictGraph.mean_one, eq, mul_comm]))

end

open scoped Classical in
/-- **The case of equality for counts.** -/
theorem count_eq_iff [∀ i, Finite (L i)] {a b r : ℕ} (hb : 0 < b) (hr : 0 < r)
    (H : SimpleGraph (Σ i, L i))
    (main : ∀ [∀ i, Fintype (L i)],
      ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ _i : Fin n, (1 / r : ℝ) =
        a / b ↔
      (∀ i j, i ≠ j → ∀ a, (0 : ℝ) < 1 / r →
        ∑ b with H.Adj ⟨i, a⟩ ⟨j, b⟩, (1 / r : ℝ) = 1 / n) ∧
      ∀ x : ∀ i, L i, (∀ _i : Fin n, (0 : ℝ) < 1 / r) → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        H.Adj ⟨i, x i⟩ ⟨j, x j⟩ → H.Adj ⟨i, x i⟩ ⟨k, x k⟩ → H.Adj ⟨j, x j⟩ ⟨k, x k⟩) :
    b * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard = a * r ^ n ↔
    (∀ i j, i ≠ j → ∀ a, n * {b | H.Adj ⟨i, a⟩ ⟨j, b⟩}.ncard = r) ∧
    ∀ x : ∀ i, L i, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      H.Adj ⟨i, x i⟩ ⟨j, x j⟩ → H.Adj ⟨i, x i⟩ ⟨k, x k⟩ → H.Adj ⟨j, x j⟩ ⟨k, x k⟩ := by
  have (i : Fin n) : Fintype (L i) := Fintype.ofFinite _
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hr'' : (0 : ℝ) < 1 / r := by positivity
  have main := main
  rw [sum_uniform, mass_uniform_iff hr (NeZero.pos n) H,
    div_eq_div_iff (by positivity) hb'.ne', mul_comm _ (b : ℝ)] at main
  simp only [hr'', forall_const] at main
  rw [← main]
  exact_mod_cast Iff.rfl

end Rows

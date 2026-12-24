module

public import ClearRows.Triples.Main
public import MoreClearRows.Certificate
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three rows without conflict: the case of equality

The certificate in `MoreClearRows.Certificate` has two terms more than it needs for the bound. In
the case of equality they vanish (`of_equality`): the conflict mass of every label is `1 / 2`, and
no label has conflicts in two rows.
-/

@[expose] public section

open Finset Function

namespace ClearRows.Triples

variable {I V : Type*} [Fintype V] {S : System I V} [Fintype I] [DecidableEq I]

/-- The mean of the goal without the two terms. -/
lemma mean_largeGoal (hI : 7 ≤ Fintype.card I) : ∃ N : ℝ, 0 < N ∧
    S.mean (fun _ (y : Place 6 → V) ↦ eval S (Fintype.card I - 7 : ℕ) (largeGoal 114) y) =
      N * (912 * expect S.prob (fun x ↦ ((Fintype.card I : ℝ) - ∑ i, hits S x i) *
        (Fintype.card I - 1 - ∑ i, hits S x i) * (Fintype.card I - 2 - ∑ i, hits S x i)) -
          114 * ((Fintype.card I : ℝ) * (Fintype.card I - 1) * (Fintype.card I - 2))) := by
  let t : ℝ := (Fintype.card I - 7 : ℕ)
  have ht : (Fintype.card I : ℝ) = 7 + t := by simp only [t]; rw [Nat.cast_sub hI]; push_cast; ring
  have hn : Size.Fits S 6 t ⟨7, 1, 6⟩ := ⟨by simp [ht], rfl, le_rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q =
      -114 * ((Fintype.card I : ℝ) * (Fintype.card I - 1) * (Fintype.card I - 2)) := ⟨_, rfl⟩
  have h1 : first S (fun (f : Fin 6 ↪ I) x ↦ eval S t (largeGoal 114) fun q ↦ x (f q.2)) =
      first S fun (_ : Fin 6 ↪ I) x ↦ 912 * (((Fintype.card I : ℝ) - ∑ i, hits S x i) *
        (Fintype.card I - 1 - ∑ i, hits S x i) * (Fintype.card I - 2 - ∑ i, hits S x i)) + q := by
    have step := first_lower hn (r := 4) (c := 2) (by norm_num)
      (p := Poly.lower ⟨7, 1, 6⟩ 2 1 (Poly.lower ⟨7, 1, 6⟩ 0 0 [([1], [])])) (by decide +kernel)
      fun _ ↦ 1
    rw [first_lower hn (r := 2) (c := 1) (by norm_num) (by decide +kernel),
      first_lower hn (r := 0) (c := 0) (by norm_num) (by decide +kernel)] at step
    simp only [mul_one, eval_const, Coeff.eval_singleton, Int.cast_one, one_mul] at step
    simp only [largeGoal, eval_append, eval_smul, first_add, first_mul_left, step, eval_const]
    congr 1
    · congr 1
      · simp [Coeff.eval]
      · refine congrArg (first S) (funext fun _ ↦ funext fun x ↦ ?_)
        push_cast
        ring
    · refine congrArg (first S) (funext fun _ ↦ funext fun x ↦ ?_)
      rw [Coeff.eval_smul, Coeff.eval_mul, Coeff.eval_mul, hq, ht]
      simp only [Size.minus, Coeff.eval]
      push_cast
      ring
  obtain ⟨N, hN, e⟩ := first_const (S := S) (K := 6) fun x ↦
    912 * (((Fintype.card I : ℝ) - ∑ i, hits S x i) *
      (Fintype.card I - 1 - ∑ i, hits S x i) * (Fintype.card I - 2 - ∑ i, hits S x i)) + q
  refine ⟨N, hN (by omega), ?_⟩
  rw [mean_eq_first (by decide +kernel), h1, e, expect_add, expect_mul_left, expect_const, hq]
  ring

/-- If the mean of a term is `0`, the term is `0` for all labels of positive weight. -/
lemma eq_zero_of_mean {K : ℕ} [NeZero K] {t : ℝ} {n : Size} (hn : n.Fits S K t) (half : Half S)
    {s : Term} (h : s.valid n = true) (hc : 0 < Coeff.eval t (s.coeff.map Int.ofNat))
    (h0 : S.mean (fun _ (y : Place K → V) ↦ eval S t (s.poly n) y) = 0) (f : Fin K ↪ I)
    (y : Place K → V) (hy : ∀ q, S.prob (f q.2) (y q) ≠ 0) :
    eval S t s.pattern y * slackProd S s.slack f y = 0 := by
  simp only [Term.poly, eval_smul, S.mean_mul_left] at h0
  replace h0 := (mul_eq_zero.mp h0).resolve_left hc.ne'
  rw [← mean_withSlack hn h] at h0
  have nonneg (f : Fin K ↪ I) (y : Place K → V) :
      0 ≤ (∏ q : Place K, S.prob (f q.2) (y q)) *
        (eval S t s.pattern y * slackProd S s.slack f y) := by
    by_cases h1 : ∏ q : Place K, S.prob (f q.2) (y q) = 0
    · rw [h1, zero_mul]
    refine mul_nonneg (prod_nonneg fun _ _ ↦ S.prob_nonneg _ _)
      (mul_nonneg (eval_pattern_nonneg S t y s) (List.prod_nonneg fun x hx ↦ ?_))
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
    linarith [half _ _ (prod_ne_zero_iff.mp h1 (place b) (mem_univ _))]
  simp only [System.mean, System.label, expect] at h0
  rw [sum_eq_zero_iff_of_nonneg fun f _ ↦ sum_nonneg fun y _ ↦ nonneg f y] at h0
  have h1 := h0 f (mem_univ f)
  rw [sum_eq_zero_iff_of_nonneg fun y _ ↦ nonneg f y] at h1
  exact (mul_eq_zero.mp (h1 y (mem_univ y))).resolve_left (prod_ne_zero_iff.mpr fun q _ ↦ hy q)

omit [Fintype I] in
/-- One value of an embedding can be chosen, and the others stay if they are different. -/
lemma exists_embedding {K : ℕ} (f : Fin K ↪ I) (a : Fin K) (i : I) :
    ∃ g : Fin K ↪ I, g a = i ∧ ∀ b, b ≠ a → f b ≠ i → g b = f b := by
  refine ⟨f.trans (Equiv.swap (f a) i).toEmbedding, by simp, fun b hb hi ↦ ?_⟩
  exact Equiv.swap_apply_of_ne_of_ne (f.injective.ne hb) hi

/-- **Equality.** The conflict mass of every label is `1 / 2`, and no label has conflicts in two
rows. -/
theorem of_equality (half : Half S) (hI : 7 ≤ Fintype.card I)
    (h : expect S.prob (fun x ↦ ((free S x).choose 3 : ℝ)) = (Fintype.card I).choose 3 / 8) :
    (∀ i u, S.prob i u ≠ 0 → S.mass i u = 1 / 2) ∧
      ∀ i j k u v w, i ≠ j → i ≠ k → j ≠ k → S.prob i u ≠ 0 → S.prob j v ≠ 0 → S.prob k w ≠ 0 →
        S.c u v = 0 ∨ S.c u w = 0 := by
  have six (u : ℕ) : (triples u : ℝ) = 6 * (u.choose 3 : ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose u 3
    have e : u.descFactorial 3 = triples u := by
      simp only [Nat.descFactorial, triples, Nat.sub_zero]
      ring
    rw [e] at h
    rw [h]
    push_cast [Nat.factorial]
    ring
  have hn : Size.Fits S 6 (Fintype.card I - 7 : ℕ) ⟨7, 1, 6⟩ :=
    ⟨by rw [Nat.cast_sub hI]; push_cast; ring, rfl, le_rfl⟩
  have t0 : (0 : ℝ) ≤ (Fintype.card I - 7 : ℕ) := Nat.cast_nonneg _
  have valid1 : Equality.slack.valid ⟨7, 1, 6⟩ = true := by decide +kernel
  have valid2 : Equality.two.valid ⟨7, 1, 6⟩ = true := by decide +kernel
  have h0 := mean_goal_nonneg hn t0 half Equality.check
  simp only [Equality.goal, eval_append, eval_smul, Coeff.eval_singleton, S.mean_add,
    S.mean_mul_left] at h0
  obtain ⟨N, N0, e⟩ := mean_largeGoal (S := S) hI
  have h1 : 912 * expect S.prob (fun x ↦ ((Fintype.card I : ℝ) - ∑ i, hits S x i) *
      (Fintype.card I - 1 - ∑ i, hits S x i) * (Fintype.card I - 2 - ∑ i, hits S x i)) -
        114 * ((Fintype.card I : ℝ) * (Fintype.card I - 1) * (Fintype.card I - 2)) ≤ 0 := by
    have h2 := expect_mono S (sub_hits_le (S := S))
    simp only [six, expect_mul_left, h] at h2
    have h3 := six (Fintype.card I)
    rw [triples, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h3
    push_cast at h3
    linarith
  have h2 := mul_nonpos_of_nonneg_of_nonpos N0.le h1
  have p1 := mean_term_nonneg hn t0 half valid1
  have p2 := mean_term_nonneg hn t0 half valid2
  rw [e] at h0
  push_cast at h0
  have pos (i : I) : ∃ u, S.prob i u ≠ 0 := by
    by_contra h3
    push Not at h3
    exact zero_ne_one ((sum_eq_zero fun u _ ↦ h3 u).symm.trans (S.sum_prob i))
  choose c hc using pos
  obtain ⟨f₀⟩ := Embedding.nonempty_of_card_le (α := Fin 6) (β := I) (by simp; omega)
  refine ⟨fun i u hu ↦ ?_, fun i j k u v w hij hik hjk hu hv hw ↦ ?_⟩
  · obtain ⟨f, hf, -⟩ := exists_embedding f₀ 0 i
    let y (q : Place 6) : V := if q = place 0 then u else c (f q.2)
    have hy (q : Place 6) : S.prob (f q.2) (y q) ≠ 0 := by
      by_cases h3 : q = place 0
      · simp only [y, ite_eq_left h3]
        rw [h3, show (place 0 : Place 6).2 = 0 from rfl, hf]
        exact hu
      · simp only [y, ite_eq_right h3]
        exact hc _
    have h4 := eq_zero_of_mean hn half valid1 (by
      simp only [Equality.slack, List.map, Coeff.eval, Int.ofNat_eq_natCast, Int.cast_natCast]
      push_cast
      positivity) (by linarith) f y hy
    have e1 : eval S (Fintype.card I - 7 : ℕ) Equality.slack.pattern y = 1 := by
      simp [Equality.slack, Term.pattern, eval, Coeff.eval, pairProd]
    have e2 : slackProd S Equality.slack.slack f y = 1 - 2 * S.mass i u := by
      simp only [Equality.slack, slackProd, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, y, ite_true]
      rw [show (place 0 : Place 6).2 = 0 from rfl, hf]
    rw [e1, e2] at h4
    linarith
  · obtain ⟨f₁, a1, -⟩ := exists_embedding f₀ 0 i
    obtain ⟨f₂, b2, b1⟩ := exists_embedding f₁ 1 j
    obtain ⟨f, c3, c1⟩ := exists_embedding f₂ 2 k
    have a2 : f₂ 0 = i := (b1 0 (by decide) (by rwa [a1])).trans a1
    have a3 : f 0 = i := (c1 0 (by decide) (by rwa [a2])).trans a2
    have b3 : f 1 = j := (c1 1 (by decide) (by rwa [b2])).trans b2
    let y (q : Place 6) : V := if q = place 0 then u else if q = place 1 then v else
      if q = place 2 then w else c (f q.2)
    have n1 : (place 1 : Place 6) ≠ place 0 := by decide
    have n2 : (place 2 : Place 6) ≠ place 0 := by decide
    have n3 : (place 2 : Place 6) ≠ place 1 := by decide
    have y0 : y (place 0) = u := ite_eq_left rfl
    have y1 : y (place 1) = v := (ite_eq_right n1).trans (ite_eq_left rfl)
    have y2 : y (place 2) = w :=
      (ite_eq_right n2).trans ((ite_eq_right n3).trans (ite_eq_left rfl))
    have hy (q : Place 6) : S.prob (f q.2) (y q) ≠ 0 := by
      by_cases h3 : q = place 0
      · rw [h3, y0, show (place 0 : Place 6).2 = 0 from rfl, a3]
        exact hu
      by_cases h4 : q = place 1
      · rw [h4, y1, show (place 1 : Place 6).2 = 1 from rfl, b3]
        exact hv
      by_cases h5 : q = place 2
      · rw [h5, y2, show (place 2 : Place 6).2 = 2 from rfl, c3]
        exact hw
      · simp only [y, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
        exact hc _
    have h4 := eq_zero_of_mean hn half valid2 (by
      simp only [Equality.two, List.map, Coeff.eval, Int.ofNat_eq_natCast, Int.cast_natCast]
      push_cast
      positivity) (by linarith) f y hy
    have e1 : eval S (Fintype.card I - 7 : ℕ) Equality.two.pattern y = S.c u v * S.c u w := by
      simp [Equality.two, Term.pattern, eval, Coeff.eval, pairProd, y0, y1, y2]
    have e2 : slackProd S Equality.two.slack f y = 1 := by simp [Equality.two, slackProd]
    rw [e1, e2, mul_one] at h4
    exact mul_eq_zero.mp h4

end ClearRows.Triples

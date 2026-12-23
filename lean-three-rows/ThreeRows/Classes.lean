module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The probability for equal classes

There are `n` rows. Every label of positive weight is in conflict with weight `1 / n` in each other
row, and conflict is transitive between different rows.

* `sum_eq_prod_of_classes`: then the probability of no conflict is `∏ k < n, (1 - k / n)`. Choose
  the labels one after the other: the neighbourhoods of `k` labels without conflicts are disjoint in
  the next row, so they have weight `k / n` there.
* `sum_uniform`, `mass_uniform_iff`: the same quantities for rows of `r` labels with weight `1 / r`.
-/

public section

open Finset

namespace ThreeRows

/-- Labels without conflicts, chosen one after the other. The distribution in row `r` is `p r`. -/
lemma sum_free {V R : Type*} [Fintype V] {p : R → V → ℝ} {c : V → V → ℝ} {q : ℝ}
    (nonneg : ∀ r v, 0 ≤ p r v) (total : ∀ r, ∑ v, p r v = 1)
    (hc : ∀ u v, c u v = 0 ∨ c u v = 1) (symm : ∀ u v, c u v = c v u)
    (mass : ∀ r s v, r ≠ s → 0 < p r v → ∑ t, p s t * c v t = q)
    (trans : ∀ r s t, r ≠ s → r ≠ t → s ≠ t → ∀ x y z, 0 < p r x → 0 < p s y → 0 < p t z →
      c x y = 1 → c x z = 1 → c y z = 1) (k : ℕ) (ρ : Fin k → R) (hρ : Function.Injective ρ) :
    ∑ z : Fin k → V, (∏ i, p (ρ i) (z i)) *
      (open scoped Classical in if ∀ i j, i ≠ j → c (z i) (z j) = 0 then 1 else 0) =
      ∏ j ∈ range k, (1 - j * q) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    let e : V × (Fin k → V) ≃ (Fin (k + 1) → V) :=
      { toFun := fun t ↦ Fin.cons (α := fun _ ↦ V) t.1 t.2
        invFun := fun z ↦ (z 0, fun i ↦ z i.succ)
        left_inv := fun _ ↦ rfl
        right_inv := fun z ↦ by ext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl }
    have hsucc : ∀ i : Fin k, ρ i.succ ≠ ρ 0 := fun i h ↦ Fin.succ_ne_zero i (hρ h)
    rw [prod_range_succ, ← ih (fun i ↦ ρ i.succ) fun i j h ↦ Fin.succ_injective _ (hρ h),
      ← e.sum_comp, Fintype.sum_prod_type_right, sum_mul]
    refine sum_congr rfl fun z _ ↦ ?_
    have e0 (v : V) : e (v, z) 0 = v := rfl
    have es (v : V) (i : Fin k) : e (v, z) i.succ = z i := rfl
    simp only [Fin.prod_univ_succ, e0, es]
    by_cases hz : ∃ i, p (ρ i.succ) (z i) = 0
    · obtain ⟨i, hi⟩ := hz
      have : ∏ i, p (ρ (Fin.succ i)) (z i) = 0 := prod_eq_zero (mem_univ i) hi
      simp [this]
    push Not at hz
    have pos i : 0 < p (ρ i.succ) (z i) := (nonneg _ _).lt_of_ne' (hz i)
    by_cases hf : ∀ i j, i ≠ j → c (z i) (z j) = 0
    · have value (v : V) : p (ρ 0) v * (∏ i, p (ρ (Fin.succ i)) (z i)) *
          (if ∀ i j, i ≠ j → c (e (v, z) i) (e (v, z) j) = 0 then 1 else 0) =
          (∏ i, p (ρ (Fin.succ i)) (z i)) * (p (ρ 0) v - ∑ i, p (ρ 0) v * c (z i) v) := by
        rcases (nonneg (ρ 0) v).eq_or_lt with h0 | h0
        · simp [← h0]
        by_cases hv : ∃ i, c (z i) v = 1
        · obtain ⟨i, hi⟩ := hv
          have other : ∀ j, j ≠ i → c (z j) v = 0 := fun j hj ↦ (hc _ _).resolve_right fun hj' ↦ by
            have := trans (ρ 0) (ρ i.succ) (ρ j.succ) (hsucc i).symm (hsucc j).symm
              (fun h ↦ hj (Fin.succ_injective _ (hρ h)).symm) v (z i) (z j) h0 (pos i) (pos j)
              (by rw [symm, hi]) (by rw [symm, hj'])
            rw [hf i j hj.symm] at this
            exact zero_ne_one this
          have no : ¬ ∀ i j, i ≠ j → c (e (v, z) i) (e (v, z) j) = 0 := fun h ↦ by
            have := h i.succ 0 (Fin.succ_ne_zero i)
            rw [es, e0, hi] at this
            exact one_ne_zero this
          rw [ite_eq_right no, Fintype.sum_eq_single i fun j hj ↦ by rw [other j hj, mul_zero], hi]
          ring
        · push Not at hv
          have hv i : c (z i) v = 0 := (hc _ _).resolve_right (hv i)
          have yes : ∀ i j, i ≠ j → c (e (v, z) i) (e (v, z) j) = 0 := by
            intro i j
            refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
            · exact fun h ↦ absurd rfl h
            · exact fun _ ↦ by rw [es, e0, symm, hv]
            · exact fun _ ↦ by rw [es, e0, hv]
            · exact fun h ↦ by rw [es, es]; exact hf i j fun h' ↦ h (by rw [h'])
          rw [ite_eq_left yes]
          simp only [hv, mul_zero, sum_const_zero]
          ring
      simp only [value]
      rw [ite_eq_left hf, ← mul_sum, sum_sub_distrib, total, sum_comm]
      simp only [mass _ _ _ (hsucc _) (pos _)]
      simp
    · have no (v : V) : ¬ ∀ i j, i ≠ j → c (e (v, z) i) (e (v, z) j) = 0 := fun h ↦
        hf fun i j hij ↦ h i.succ j.succ fun h' ↦ hij (Fin.succ_injective _ h')
      simp only [no, hf, ite_false, mul_zero, sum_const_zero, zero_mul]

variable {n : ℕ} {L : Fin n → Type*} [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ}
  {G : SimpleGraph (Σ i, L i)}

open scoped Classical in
/-- **Equal classes attain the bound.** -/
theorem sum_eq_prod_of_classes (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1) {q : ℝ}
    (mass : ∀ i j, i ≠ j → ∀ a, 0 < w ⟨i, a⟩ → ∑ b with G.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩ = q)
    (trans : ∀ x : ∀ i, L i, (∀ i, 0 < w ⟨i, x i⟩) → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      G.Adj ⟨i, x i⟩ ⟨j, x j⟩ → G.Adj ⟨i, x i⟩ ⟨k, x k⟩ → G.Adj ⟨j, x j⟩ ⟨k, x k⟩) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ =
      ∏ k ∈ range n, (1 - k * q) := by
  let p (r : Fin n) (v : Σ i, L i) : ℝ := if v.1 = r then w v else 0
  let c (u v : Σ i, L i) : ℝ := if v.1 ≠ u.1 ∧ G.Adj u v then 1 else 0
  have pos {r : Fin n} {v : Σ i, L i} (h : 0 < p r v) : v.1 = r ∧ 0 < w v := by
    by_cases hv : v.1 = r
    · exact ⟨hv, by simpa [p, hv] using h⟩
    · simp [p, hv] at h
  have hc {u v : Σ i, L i} (h : c u v = 1) : G.Adj u v := by
    by_contra h'
    simp [c, h'] at h
  have key := sum_free (p := p) (c := c) (q := q)
    (fun r v ↦ by simp only [p]; split_ifs; exacts [nonneg v, le_rfl])
    (fun r ↦ by
      simp only [p]
      rw [Fintype.sum_sigma, Fintype.sum_eq_single r fun i hi ↦ by simp [hi]]
      simpa using total r)
    (fun u v ↦ by simp only [c]; split_ifs <;> simp)
    (fun u v ↦ if_congr (by rw [G.adj_comm, ne_comm]) rfl rfl)
    (by
      rintro r s ⟨i, a⟩ hrs h
      obtain ⟨rfl, ha⟩ := pos h
      rw [← mass i s hrs a ha, Fintype.sum_sigma,
        Fintype.sum_eq_single s fun k hk ↦ by simp [p, hk], sum_filter]
      refine sum_congr rfl fun b _ ↦ ?_
      simp [p, c, hrs.symm])
    (by
      rintro r s t hrs hrt hst ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ hx hy hz h1 h2
      obtain ⟨rfl, hx⟩ := pos hx
      obtain ⟨rfl, hy⟩ := pos hy
      obtain ⟨rfl, hz⟩ := pos hz
      have base (i : Fin n) : ∃ l, 0 < w ⟨i, l⟩ := by
        by_contra! h
        have := (sum_nonpos fun l (_ : l ∈ univ) ↦ h l).trans_lt one_pos
        exact this.ne (total i)
      choose b hb using base
      let f := Function.update (Function.update (Function.update b i x) j y) k z
      have fi : f i = x := by
        simp only [f]
        rw [Function.update_of_ne hrt, Function.update_of_ne hrs, Function.update_self]
      have fj : f j = y := by
        simp only [f]
        rw [Function.update_of_ne hst, Function.update_self]
      have fk : f k = z := by simp only [f]; rw [Function.update_self]
      have hf : ∀ l, 0 < w ⟨l, f l⟩ := fun l ↦ by
        by_cases hk : l = k
        · subst hk; rwa [fk]
        by_cases hj : l = j
        · subst hj; rwa [fj]
        by_cases hi : l = i
        · subst hi; rwa [fi]
        simp only [f]
        rw [Function.update_of_ne hk, Function.update_of_ne hj, Function.update_of_ne hi]
        exact hb l
      have := trans f hf i j k hrs hrt hst (by rw [fi, fj]; exact hc h1)
        (by rw [fi, fk]; exact hc h2)
      rw [fj, fk] at this
      exact ite_eq_left ⟨hst.symm, this⟩)
    n id Function.injective_id
  rw [← key, sum_filter]
  refine Fintype.sum_of_injective (fun x i ↦ (⟨i, x i⟩ : Σ i, L i)) (fun x x' h ↦ ?_) _ _
    (fun z hz ↦ ?_) fun x ↦ ?_
  · ext i
    simpa using congrFun h i
  · have : ∃ i, (z i).1 ≠ i := by
      by_contra! hall
      refine hz ⟨fun i ↦ hall i ▸ (z i).2, funext fun i ↦ ?_⟩
      exact Sigma.ext (hall i).symm (by simp)
    obtain ⟨i, hi⟩ := this
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_mul]
  · have : (∀ i j, i ≠ j → c ⟨i, x i⟩ ⟨j, x j⟩ = 0) ↔
        ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩ :=
      forall₃_congr fun i j hij ↦ by simp [c, hij.symm]
    simp only [this, mul_ite, mul_one, mul_zero]
    refine if_congr Iff.rfl (prod_congr rfl fun i _ ↦ ?_) rfl
    simp [p]

open scoped Classical in
/-- The probability of no conflict for rows of `r` labels with equal weights. -/
lemma sum_uniform (r : ℕ) (G : SimpleGraph (Σ i, L i)) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ _i : Fin n, (1 / r : ℝ) =
      {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard / r ^ n := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  simp only [prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul]
  rw [one_div_pow, mul_one_div]

open scoped Classical in
/-- Conflict weight `1 / n` in each other row, for equal weights. -/
lemma mass_uniform_iff {r : ℕ} (hr : 0 < r) (hn : 0 < n) (G : SimpleGraph (Σ i, L i)) :
    (∀ i j, i ≠ j → ∀ a, (0 : ℝ) < 1 / r → ∑ b with G.Adj ⟨i, a⟩ ⟨j, b⟩, (1 / r : ℝ) = 1 / n) ↔
      ∀ i j, i ≠ j → ∀ a, n * {b | G.Adj ⟨i, a⟩ ⟨j, b⟩}.ncard = r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine forall₄_congr fun i j _ a ↦ ?_
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, sum_const, nsmul_eq_mul, mul_one_div,
    div_eq_div_iff hr'.ne' hn'.ne', one_mul, mul_comm]
  refine ⟨fun h ↦ by exact_mod_cast h (by positivity), fun h _ ↦ by exact_mod_cast h⟩

end ThreeRows

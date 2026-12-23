module

public import ClearSets.AllSizes.Step
public import Transversals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the count of independent transversals to labels with weights

`Transversals.uniform_count` counts independent transversals in rows of `2 * d` labels. A row with
weights is replaced by `2 * d` places. The label `v` gets `⌊2 * d * μ v⌋` of them, and the few
places that remain get no label and no conflict. For large `d` the choices with such a place do not
matter.

* `pow_le_moment`: all rows are clear with probability at least `(1 / 40) ^ n`.
-/

@[expose] public section

namespace ClearSets.Weighted

open Finset OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical

/-- Places for the labels, with the given numbers of places. -/
lemma exists_places {V : Type*} [Fintype V] (N : V → ℕ) {k : ℕ} (hN : ∑ v, N v ≤ k) :
    ∃ c : Fin k → Option V,
      (∀ v, #{a | c a = some v} = N v) ∧ #{a | c a = none} = k - ∑ v, N v := by
  let e : Fin k ≃ (Σ v, Fin (N v)) ⊕ Fin (k - ∑ v, N v) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_sigma]
    omega)
  let f : (Σ v, Fin (N v)) ⊕ Fin (k - ∑ v, N v) → Option V :=
    Sum.elim (fun p ↦ some p.1) fun _ ↦ none
  have h (o : Option V) : #{a | f (e a) = o} = ∑ p, if f p = o then 1 else 0 := by
    rw [card_filter]
    exact e.sum_comp fun p ↦ if f p = o then 1 else 0
  refine ⟨fun a ↦ f (e a), fun v ↦ ?_, ?_⟩
  · rw [h, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp [f]
  · rw [h, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp [f]

variable {I V : Type*} [Fintype I] [Fintype V] {μ : I → V → ℝ} {G : SimpleGraph (I × V)}

/-- The conflicts between places. -/
def placeGraph {n k : ℕ} (G : SimpleGraph (I × V)) (e : Fin n ≃ I) (c : I → Fin k → Option V) :
    SimpleGraph (Fin n × Fin k) where
  Adj p q := ∃ u v, c (e p.1) p.2 = some u ∧ c (e q.1) q.2 = some v ∧ G.Adj (e p.1, u) (e q.1, v)
  symm := ⟨fun _ _ ⟨u, v, h1, h2, h3⟩ ↦ ⟨v, u, h2, h1, h3.symm⟩⟩
  loopless := ⟨fun p ⟨u, v, h1, h2, h3⟩ ↦ by
    obtain rfl : u = v := Option.some.inj (h1.symm.trans h2)
    exact G.irrefl h3⟩

/-- The probability that all rows are clear is at least the share of the independent transversals
among all choices of places, up to the choices with an empty place. -/
lemma count_le (h : System μ G) {d : ℕ} (hd : 1 ≤ d) (hI : 1 ≤ Fintype.card I) :
    ((1 : ℝ) / 40) ^ Fintype.card I ≤ moment μ G univ (Fintype.card I) +
      Fintype.card I * Fintype.card V / (2 * d) := by
  set n := Fintype.card I with hn
  have d0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have k0 : (0 : ℝ) < 2 * d := by linarith
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let N (i : I) (v : V) : ℕ := ⌊2 * d * μ i v⌋₊
  have N1 (i : I) (v : V) : (N i v : ℝ) ≤ 2 * d * μ i v :=
    Nat.floor_le (mul_nonneg k0.le (h.nonneg i v))
  have N2 (i : I) (v : V) : 2 * d * μ i v ≤ N i v + 1 := (Nat.lt_floor_add_one _).le
  have N3 (i : I) : ∑ v, N i v ≤ 2 * d := by
    have h1 : ((∑ v, N i v : ℕ) : ℝ) ≤ (2 * d : ℕ) := by
      push_cast
      refine (sum_le_sum fun v _ ↦ N1 i v).trans_eq ?_
      rw [← mul_sum, h.sum_one, mul_one]
    exact_mod_cast h1
  choose c c1 c2 using fun i ↦ exists_places (N i) (N3 i)
  have c3 (i : I) : (#{a | c i a = none} : ℝ) ≤ Fintype.card V := by
    rw [c2, Nat.cast_sub (N3 i)]
    have h1 := sum_le_sum fun v (_ : v ∈ univ) ↦ N2 i v
    rw [← mul_sum, h.sum_one, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
    push_cast
    linarith
  let H := placeGraph G e c
  -- The degrees.
  have hdeg (p : Fin n × Fin (2 * d)) : degree H p ≤ d := by
    have h0 : degree H p = #{q | H.Adj p q} := by
      rw [degree]
    rw [h0]
    rcases hp : c (e p.1) p.2 with _ | u
    · have : ({q | H.Adj p q} : Finset _) = ∅ := filter_eq_empty_iff.mpr fun q _ ⟨u, v, h1, _⟩ ↦ by
        rw [hp] at h1
        exact absurd h1 (by simp)
      rw [this, card_empty]
      exact Nat.zero_le d
    have h1 : (#{q | H.Adj p q} : ℝ) ≤ ∑ k, ∑ v,
        if G.Adj (e p.1, u) (k, v) then (N k v : ℝ) else 0 := by
      rw [← sum_boole, Fintype.sum_prod_type, ← e.sum_comp]
      refine sum_le_sum fun k _ ↦ ?_
      have h2 (v : V) : (if G.Adj (e p.1, u) (e k, v) then (N (e k) v : ℝ) else 0) =
          ∑ a, if c (e k) a = some v ∧ G.Adj (e p.1, u) (e k, v) then 1 else 0 := by
        by_cases h3 : G.Adj (e p.1, u) (e k, v)
        · simp only [h3, and_true, ite_true, sum_boole, c1]
        · simp only [h3, and_false, ite_false, sum_const_zero]
      simp only [h2]
      rw [sum_comm]
      refine sum_le_sum fun a _ ↦ ?_
      have h4 (v : V) : (0 : ℝ) ≤
          if c (e k) a = some v ∧ G.Adj (e p.1, u) (e k, v) then 1 else 0 := by
        split_ifs <;> norm_num
      by_cases h3 : H.Adj p (k, a)
      · rw [ite_eq_left h3]
        obtain ⟨u', v, h5, h6, h7⟩ := h3
        obtain rfl : u = u' := Option.some.inj (hp.symm.trans h5)
        exact (ite_eq_left (⟨h6, h7⟩ : c (e k) a = some v ∧ G.Adj (e p.1, u) (e k, v))).ge.trans
          (single_le_sum (fun v _ ↦ h4 v) (mem_univ v))
      · rw [ite_eq_right h3]
        exact sum_nonneg fun v _ ↦ h4 v
    have h2 : ∑ k, ∑ v, (if G.Adj (e p.1, u) (k, v) then (N k v : ℝ) else 0) ≤
        2 * d * ∑ k, load μ G (e p.1, u) k := by
      simp only [load, mul_sum]
      refine sum_le_sum fun k _ ↦ sum_le_sum fun v _ ↦ ?_
      split_ifs
      exacts [N1 k v, (mul_zero _).ge]
    have h3 := mul_le_mul_of_nonneg_left (h.sum_load (e p.1, u)) k0.le
    have h4 : (#{q | H.Adj p q} : ℝ) ≤ d := by linarith
    exact_mod_cast h4
  have hcount := Transversals.uniform_count hI hd H hdeg
  -- The choices of places.
  let good (x : I → V) : Prop := ∀ i k, ¬ G.Adj (i, x i) (k, x k)
  have b1 : (transversalCount n d H : ℝ) ≤
      ∑ x : I → V, (if good x then ∏ i, (N i (x i) : ℝ) else 0) +
        ∑ i : Fin n, (Fintype.card V : ℝ) * (2 * d) ^ (n - 1) := by
    have h0 : transversalCount n d H = #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j →
        ¬ H.Adj (i, f i) (j, f j)} := by
      rw [transversalCount]
    have h1 : ({f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ H.Adj (i, f i) (j, f j)} : Finset _) ⊆
        ({x | good x} : Finset (I → V)).biUnion (fun x ↦ Fintype.piFinset fun i ↦
          ({a | c (e i) a = some (x (e i))} : Finset (Fin (2 * d)))) ∪
        (univ : Finset (Fin n)).biUnion fun i ↦ Fintype.piFinset fun j ↦
          if j = i then ({a | c (e i) a = none} : Finset (Fin (2 * d))) else univ := by
      intro f hf
      have hf := (mem_filter.mp hf).2
      rw [mem_union, mem_biUnion, mem_biUnion]
      by_cases h2 : ∃ i, c (e i) (f i) = none
      · obtain ⟨i, hi⟩ := h2
        refine .inr ⟨i, mem_univ i, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
        by_cases hj : j = i
        · subst hj
          simp [hi]
        · simp [hj]
      · push Not at h2
        choose x hx using fun i ↦ Option.ne_none_iff_exists'.mp (h2 i)
        refine .inl ⟨fun i ↦ x (e.symm i), mem_filter.mpr ⟨mem_univ _, fun i k hA ↦ ?_⟩,
          Fintype.mem_piFinset.mpr fun i ↦ by simp [hx]⟩
        have h3 : H.Adj (e.symm i, f (e.symm i)) (e.symm k, f (e.symm k)) :=
          ⟨x (e.symm i), x (e.symm k), hx _, hx _, by simpa using hA⟩
        exact hf _ _ (fun h4 ↦ h.row_ne _ _ hA (e.symm.injective h4)) h3
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
      (add_le_add card_biUnion_le card_biUnion_le))
    rw [h0]
    refine (Nat.cast_le.mpr h2).trans ?_
    push_cast
    refine add_le_add (le_of_eq ?_) (sum_le_sum fun i _ ↦ ?_)
    · rw [sum_filter]
      refine sum_congr rfl fun x _ ↦ if_congr Iff.rfl ?_ rfl
      rw [Fintype.card_piFinset, Nat.cast_prod, ← e.prod_comp]
      exact prod_congr rfl fun i _ ↦ by rw [c1]
    · rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i), ite_eq_left rfl,
        prod_congr rfl fun j hj ↦ by rw [ite_eq_right (ne_of_mem_erase hj)], prod_const,
        card_erase_of_mem (mem_univ i), card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (c3 (e i)) (by positivity)
  have b2 : ∑ x : I → V, (if good x then ∏ i, (N i (x i) : ℝ) else 0) ≤
      (2 * d) ^ n * moment μ G univ n := by
    rw [moment, mean, mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    have h1 : 0 ≤ ∏ i, μ i (x i) := prod_nonneg fun i _ ↦ h.nonneg i _
    split_ifs with hx
    · have h2 : clear G univ x = univ := eq_univ_iff_forall.mpr fun i ↦
        mem_clear.mpr ⟨mem_univ i, fun k _ ↦ hx i k⟩
      rw [num, h2, card_univ, ← hn, Nat.choose_self, Nat.cast_one, mul_one, hn, ← card_univ,
        ← prod_const, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ N1 i (x i)
    · exact mul_nonneg (by positivity) (mul_nonneg h1 num_nonneg)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b1
  have b3 := hcount.trans (b1.trans (add_le_add_left b2 _))
  have k1 : (0 : ℝ) < (2 * d) ^ n := by positivity
  have k2 : (2 * d : ℝ) ^ n = (2 * d) ^ (n - 1) * (2 * d) := by
    rw [← pow_succ, Nat.sub_add_cancel hI]
  have k3 : ((d : ℝ) / 20) ^ n = (2 * d) ^ n * (1 / 40) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  have k4 : (n : ℝ) * (Fintype.card V * (2 * d) ^ (n - 1)) =
      (2 * d) ^ n * (n * Fintype.card V / (2 * d)) := by
    rw [k2]
    field_simp
  rw [k3, k4, ← mul_add] at b3
  exact le_of_mul_le_mul_left b3 k1

/-- **All rows are clear** with probability at least `(1 / 40) ^ n`. -/
theorem pow_le_moment (h : System μ G) :
    ((1 : ℝ) / 40) ^ Fintype.card I ≤ moment μ G univ (Fintype.card I) := by
  rcases Nat.eq_zero_or_pos (Fintype.card I) with h0 | h0
  · have e : num G univ 0 = fun _ ↦ 1 := funext fun x ↦ by simp [num]
    rw [h0, moment, e, mean_const h.law, pow_zero]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨d, hd⟩ := exists_nat_ge (max 1 ((Fintype.card I * Fintype.card V : ℝ) / ε))
  have h1 : 1 ≤ d := by exact_mod_cast (le_max_left _ _).trans hd
  have h2 := (le_max_right _ _).trans hd
  rw [div_le_iff₀ hε] at h2
  have d0 : (0 : ℝ) < d := Nat.cast_pos.mpr h1
  refine (count_le h h1 h0).trans (add_le_add_right ?_ _)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Sets of any number of clear rows.** -/
theorem all_le_moment (h : System μ G) (m : ℕ) :
    ((Fintype.card I).choose m : ℝ) * (1 / 40) ^ Fintype.card I ≤ moment μ G univ m := by
  refine (mul_le_mul_of_nonneg_left (pow_le_moment h) (Nat.cast_nonneg _)).trans ?_
  rw [moment, moment, ← mean_mul_left]
  refine mean_mono h.law fun x _ ↦ ?_
  have h1 : #(clear G univ x) ≤ Fintype.card I := card_le_univ _
  rcases h1.lt_or_eq with h2 | h2
  · rw [num, Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, mul_zero]
    exact num_nonneg
  · rw [num, num, h2, Nat.choose_self, Nat.cast_one, mul_one]

end ClearSets.Weighted

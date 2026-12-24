module

public import OMAStatements.S_independent_transversals_count_at_twice_maximum_degree
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The weighted switching inequality `H2` is false

`H2` is a hypothesis of a reduction of the conjecture that a graph with `n` parts of size `2 * d`
and maximum degree `d` has at least `2 * d ^ n` independent transversals (weighted switches:
Cameron-Lyons; published reduction: science-prince). The conjecture itself is not affected.

For small `t` only the coefficients of `t ^ 2` matter. Let `N₀` and `N₁` be the numbers of choices
with no conflict and with exactly one. Switching the label of a row in conflict shows that `H2`
gives `2 * N₁ ≤ n * (n - 1) * N₀`. The weaker `SecondCondition` gives the same.

The counterexample has `n = 3953` and `d = 16`. Each row of a chain has two halves, and the second
half of a row is joined to the first half of the next one. Without conflict, no choice goes from the
second half of a row to the first half of the next, so it uses a free half at one end of the chain
or at both. At each free end half hang 16 hubs, which make this half unlikely: every hub costs a
factor of at least 2. With one conflict the choice can avoid both free halves. So `N₁ / N₀` is
larger than `n * (n - 1) / 2`.
-/

@[expose] public section

namespace OMA.NotH2

open Finset

/-- Hypothesis `H2` of the reduction, copied word for word. -/
def H2 : Prop :=
  open Classical in
  ∀ (n d : ℕ), 2 ≤ n → 2 ≤ d →
    ∀ G : SimpleGraph (Fin n × Fin (2 * d)),
      (∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ d) →
      (∀ i x y, ¬ G.Adj (i, x) (i, y)) →
      ∀ t : ℝ, 0 < t → t < 1 →
        let K (f : Fin n → Fin (2 * d)) : ℕ :=
          (Finset.univ.filter (fun p : Fin n × Fin n =>
            p.1 ≠ p.2 ∧ G.Adj (p.1, f p.1) (p.2, f p.2))).card
        let row (f : Fin n → Fin (2 * d)) (i : Fin n) (y : Fin (2 * d)) : ℕ :=
          (Finset.univ.filter (fun j : Fin n => i ≠ j ∧ G.Adj (i, y) (j, f j))).card
        (d : ℝ) * (∑ f : Fin n → Fin (2 * d), (K f : ℝ) * ((K f : ℝ) - 1) * t ^ K f) ≤
          ((n : ℝ) - 1) * (∑ f : Fin n → Fin (2 * d),
            (∑ i : Fin n, ∑ y : Fin (2 * d),
              (↑(row f i (f i) - row f i y : ℕ) : ℝ) ^ 2) * t ^ K f)

/-- The weaker inequality (`SignCondition`) through which the reduction uses `H2`. -/
def SecondCondition : Prop :=
  open Classical in
  ∀ (n d : ℕ), 2 ≤ n → 2 ≤ d →
    ∀ G : SimpleGraph (Fin n × Fin (2 * d)),
      (∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ d) →
      (∀ i x y, ¬ G.Adj (i, x) (i, y)) →
      ∀ t : ℝ, 0 < t → t < 1 →
        let K (f : Fin n → Fin (2 * d)) : ℕ :=
          (Finset.univ.filter (fun p : Fin n × Fin n =>
            p.1 ≠ p.2 ∧ G.Adj (p.1, f p.1) (p.2, f p.2))).card
        ∑ f : Fin n → Fin (2 * d),
          ((K f : ℝ) * ((K f : ℝ) - 1) - t ^ 2 * ((n : ℝ) - K f) * ((n : ℝ) - K f - 1)) *
            t ^ K f ≤ 0

/-! ### Conflicts -/

section General

open Classical in
/-- Ordered pairs of rows whose chosen labels are adjacent. -/
noncomputable def conf {I L : Type} [Fintype I] (G : SimpleGraph (I × L)) (f : I → L) : ℕ :=
  (univ.filter fun p : I × I => p.1 ≠ p.2 ∧ G.Adj (p.1, f p.1) (p.2, f p.2)).card

open Classical in
/-- Chosen neighbours of the label `y` of row `i`. -/
noncomputable def nb {I L : Type} [Fintype I] (G : SimpleGraph (I × L)) (f : I → L) (i : I)
    (y : L) : ℕ :=
  (univ.filter fun j : I => i ≠ j ∧ G.Adj (i, y) (j, f j)).card

variable {I L : Type} [Fintype I] {G : SimpleGraph (I × L)} {f : I → L}

lemma conf_eq_zero : conf G f = 0 ↔ ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j) := by
  simp [conf, filter_eq_empty_iff]

lemma nb_eq_zero {i : I} {y : L} : nb G f i y = 0 ↔ ∀ j, i ≠ j → ¬ G.Adj (i, y) (j, f j) := by
  simp [nb, filter_eq_empty_iff]

lemma two_mul_nb_le (i : I) : 2 * nb G f i (f i) ≤ conf G f := by
  classical
  unfold nb conf
  set N := univ.filter fun j : I => i ≠ j ∧ G.Adj (i, f i) (j, f j) with hN
  have h1 : (N.image fun j => (i, j)).card = N.card :=
    card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).2
  have h2 : (N.image fun j => (j, i)).card = N.card :=
    card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1
  have hd : Disjoint (N.image fun j => (i, j)) (N.image fun j => (j, i)) := by
    rw [disjoint_left]
    rintro p hp hq
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    obtain ⟨b, hb, h⟩ := mem_image.1 hq
    have := (mem_filter.1 ha).2.1
    exact this (Prod.ext_iff.1 h).2
  rw [two_mul]
  nth_rewrite 1 [← h1]
  rw [← h2, ← card_union_of_disjoint hd]
  apply card_le_card
  intro p hp
  rcases mem_union.1 hp with hp | hp <;> obtain ⟨a, ha, rfl⟩ := mem_image.1 hp <;>
    have ha' := (mem_filter.1 ha).2
  · exact mem_filter.2 ⟨mem_univ _, ha'⟩
  · exact mem_filter.2 ⟨mem_univ _, ha'.1.symm, ha'.2.symm⟩

lemma conf_ne_one : conf G f ≠ 1 := by
  intro h
  have h0 : ∀ i, nb G f i (f i) = 0 := fun i => by
    have := two_mul_nb_le (G := G) (f := f) i
    omega
  have : conf G f = 0 := conf_eq_zero.2 fun i j hij => nb_eq_zero.1 (h0 i) j hij
  omega

/-- If the only conflict lies in row `i`, a label without neighbours there removes it. -/
lemma conf_update [DecidableEq I] {i : I} {y : L} (h2 : conf G f = 2)
    (h1 : nb G f i (f i) ≠ 0) (h0 : nb G f i y = 0) : conf G (Function.update f i y) = 0 := by
  classical
  rw [conf_eq_zero]
  intro a b hab
  rw [nb_eq_zero] at h0
  by_cases ha : a = i
  · subst ha
    simpa [Function.update_of_ne hab.symm] using h0 b hab
  by_cases hb : b = i
  · subst hb
    intro h
    exact h0 a hab.symm (by simpa [Function.update_of_ne hab] using h.symm)
  rw [Function.update_of_ne ha, Function.update_of_ne hb]
  intro h
  have : ∃ j, i ≠ j ∧ G.Adj (i, f i) (j, f j) := by
    by_contra hc
    push Not at hc
    exact h1 (nb_eq_zero.2 hc)
  obtain ⟨j, hij, hj⟩ := this
  have h3 : 3 ≤ conf G f := by
    have hc : ({(a, b), (i, j), (j, i)} : Finset (I × I)).card = 3 :=
      card_eq_three.2 ⟨(a, b), (i, j), (j, i), by simp [ha], by simp [hb], by simp [hij], rfl⟩
    rw [← hc]
    apply card_le_card
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    simp only [mem_filter, mem_univ, true_and]
    rcases hp with rfl | rfl | rfl
    exacts [⟨hab, h⟩, ⟨hij, hj⟩, ⟨hij.symm, hj.symm⟩]
  omega

end General

/-! ### The coefficient of `t ^ 2` -/

lemma coeff_two_nonpos (P : Polynomial ℝ) (h0 : P.coeff 0 = 0) (h1 : P.coeff 1 = 0)
    (h : ∀ t : ℝ, 0 < t → t < 1 → P.eval t ≤ 0) : P.coeff 2 ≤ 0 := by
  obtain ⟨Q, rfl⟩ : Polynomial.X ^ 2 ∣ P := Polynomial.X_pow_dvd_iff.2 fun m hm => by
    interval_cases m <;> assumption
  have hc : (Polynomial.X ^ 2 * Q).coeff 2 = Q.eval 0 := by
    have := Polynomial.coeff_X_pow_mul Q 2 0
    rw [zero_add] at this
    rw [this, Polynomial.coeff_zero_eq_eval_zero]
  rw [hc]
  have ht : Filter.Tendsto (fun t => Q.eval t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Q.eval 0)) :=
    (Q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have h3 := h t ht.1 ht.2
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h3
  exact nonpos_of_mul_nonpos_right h3 (pow_pos ht.1 2)

section Coefficients

open Polynomial in
/-- A sum of monomials that is nonpositive on `(0, 1)` and has no terms of degree 0 and 1. -/
lemma sum_two_nonpos {α : Type} [Fintype α] (e : α → ℕ) (c : α → ℝ)
    (h0 : ∀ x, e x = 0 → c x = 0) (h1 : ∀ x, e x = 1 → c x = 0)
    (h : ∀ t : ℝ, 0 < t → t < 1 → ∑ x, c x * t ^ e x ≤ 0) :
    ∑ x, (if e x = 2 then c x else 0) ≤ 0 := by
  have hc (m : ℕ) : (∑ x, C (c x) * X ^ e x : ℝ[X]).coeff m = ∑ x, if e x = m then c x else 0 := by
    rw [finsetSum_coeff]
    refine sum_congr rfl fun x _ => ?_
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hx : e x = m
    · simp [hx]
    · simp [hx, Ne.symm hx]
  rw [← hc]
  apply coeff_two_nonpos
  · rw [hc]
    exact sum_eq_zero fun x _ => by split_ifs with hx; exacts [h0 x hx, rfl]
  · rw [hc]
    exact sum_eq_zero fun x _ => by split_ifs with hx; exacts [h1 x hx, rfl]
  · intro t ht0 ht1
    simpa [eval_finsetSum] using h t ht0 ht1

variable {n d : ℕ}

/-- Choices with `k` ordered conflicting pairs. -/
noncomputable def cnt {I L : Type} [Fintype I] [Fintype L] (G : SimpleGraph (I × L)) (k : ℕ) : ℕ :=
  Nat.card {f : I → L // conf G f = k}

lemma sum_ite_conf (G : SimpleGraph (Fin n × Fin (2 * d))) (k : ℕ) (c : ℝ) :
    ∑ f, (if conf G f = k then c else 0) = cnt G k * c := by
  classical
  rw [← sum_filter, sum_const, nsmul_eq_mul, cnt, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The number of pairs (label, chosen neighbour) is at most `n * d`. -/
lemma sum_nb_le (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hG : ∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ d)
    (g : Fin n → Fin (2 * d)) : ∑ i, ∑ z, nb G g i z ≤ n * d := by
  classical
  have h1 : ∑ i, ∑ z, nb G g i z =
      ∑ j, ∑ v : Fin n × Fin (2 * d), if v.1 ≠ j ∧ G.Adj v (j, g j) then 1 else 0 := by
    simp only [nb, card_filter]
    rw [← Fintype.sum_prod_type', sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun v _ => by simp
  rw [h1]
  calc _ ≤ ∑ _j : Fin n, d := sum_le_sum fun j _ => ?_
    _ = n * d := by simp
  refine le_trans ?_ (hG (j, g j))
  unfold OMA.S_independent_transversals_count_at_twice_maximum_degree.degree
  rw [← card_filter]
  exact card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.2.symm⟩

/-- Switching the label of a row in conflict. -/
lemma sum_drop_le (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hG : ∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ d) :
    ∑ f, (if conf G f = 2 then ∑ i, ∑ y, (nb G f i (f i) - nb G f i y) ^ 2 else 0) ≤
      cnt G 0 * (n * d) := by
  classical
  let T := (Fin n → Fin (2 * d)) × Fin n × Fin (2 * d)
  let A : Finset T := univ.filter fun p =>
    conf G p.1 = 2 ∧ nb G p.1 p.2.1 (p.1 p.2.1) ≠ 0 ∧ nb G p.1 p.2.1 p.2.2 = 0
  let U : Finset T := univ.filter fun p => conf G p.1 = 0 ∧ nb G p.1 p.2.1 p.2.2 ≠ 0
  have h1 : ∑ f, (if conf G f = 2 then ∑ i, ∑ y, (nb G f i (f i) - nb G f i y) ^ 2 else 0) ≤
      A.card := by
    simp only [A, card_filter, T, Fintype.sum_prod_type]
    refine sum_le_sum fun f _ => ?_
    split_ifs with hf
    · refine sum_le_sum fun i _ => sum_le_sum fun y _ => ?_
      have h2 := two_mul_nb_le (G := G) (f := f) i
      have h3 : nb G f i (f i) ≤ 1 := by omega
      by_cases ha : nb G f i (f i) = 0
      · simp [ha]
      · by_cases hb : nb G f i y = 0
        · have : nb G f i (f i) = 1 := by omega
          simp [hf, hb, this]
        · have : nb G f i (f i) - nb G f i y = 0 := by omega
          simp [this]
    · exact Nat.zero_le _
  have h2 : A.card ≤ U.card := by
    refine card_le_card_of_injOn
      (fun p : T => (Function.update p.1 p.2.1 p.2.2, p.2.1, p.1 p.2.1)) ?_ ?_
    · rintro ⟨f, i, y⟩ hp
      obtain ⟨-, h2, h1, h0⟩ := mem_filter.1 hp
      refine mem_filter.2 ⟨mem_univ _, conf_update h2 h1 h0, ?_⟩
      have e : nb G (Function.update f i y) i (f i) = nb G f i (f i) := by
        unfold nb
        congr 1
        ext j
        simp only [mem_filter, mem_univ, true_and]
        refine and_congr_right fun hj => ?_
        rw [Function.update_of_ne (Ne.symm hj)]
      exact fun h => h1 (e.symm.trans h)
    · rintro ⟨f, i, y⟩ - ⟨f', i', y'⟩ - h
      obtain ⟨hf, h'⟩ := Prod.ext_iff.1 h
      obtain ⟨hi, hx⟩ := Prod.ext_iff.1 h'
      dsimp only at hf hi hx
      subst hi
      have hy : y = y' := by simpa using congrFun hf i
      have : f = f' := by
        funext j
        by_cases hj : j = i
        · rw [hj, hx]
        · simpa [Function.update_of_ne hj] using congrFun hf j
      rw [this, hy]
  have h3 : U.card ≤ cnt G 0 * (n * d) := by
    have : cnt G 0 * (n * d) = ∑ g, if conf G g = 0 then n * d else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, cnt, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    rw [this]
    simp only [U, card_filter, T, Fintype.sum_prod_type]
    refine sum_le_sum fun g _ => ?_
    split_ifs with hg
    · refine le_trans (sum_le_sum fun i _ => sum_le_sum fun z _ => ?_) (sum_nb_le G hG g)
      split_ifs with h
      · exact Nat.one_le_iff_ne_zero.2 h.2
      · exact Nat.zero_le _
    · simp [hg]
  exact h1.trans (h2.trans h3)

/-- What `SecondCondition` says for small `t`. -/
lemma of_second (h : SecondCondition) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hG : ∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ d)
    (hi : ∀ i x y, ¬ G.Adj (i, x) (i, y)) :
    (cnt G 2 : ℝ) * 2 ≤ cnt G 0 * (n * (n - 1)) := by
  classical
  have key := sum_two_nonpos (α := (Fin n → Fin (2 * d)) ⊕ (Fin n → Fin (2 * d)))
    (Sum.elim (fun f => conf G f) fun f => conf G f + 2)
    (Sum.elim (fun f => (conf G f : ℝ) * (conf G f - 1))
      fun f => -(((n : ℝ) - conf G f) * (n - conf G f - 1)))
    (by rintro (f | f) hf <;> simp_all) (by
      rintro (f | f) hf
      · exact absurd hf conf_ne_one
      · simp at hf) (by
      intro t h0 h1
      have := h n d hn hd G hG hi t h0 h1
      refine le_trans (le_of_eq ?_) this
      rw [Fintype.sum_sum_type, ← sum_add_distrib]
      refine sum_congr rfl fun f _ => ?_
      have hK : (univ.filter fun p : Fin n × Fin n =>
          p.1 ≠ p.2 ∧ G.Adj (p.1, f p.1) (p.2, f p.2)).card = conf G f := by
        unfold conf; congr
      simp only [Sum.elim_inl, Sum.elim_inr]
      simp only [hK]
      ring)
  rw [Fintype.sum_sum_type] at key
  have h1 : ∑ f, (if conf G f = 2 then (conf G f : ℝ) * (conf G f - 1) else 0) = cnt G 2 * 2 := by
    rw [← sum_ite_conf]
    refine sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · rw [hf]; norm_num
    · rfl
  have h2 : ∑ f, (if conf G f + 2 = 2 then -(((n : ℝ) - conf G f) * (n - conf G f - 1)) else 0) =
      cnt G 0 * -((n : ℝ) * (n - 1)) := by
    rw [← sum_ite_conf]
    refine sum_congr rfl fun f _ => ?_
    by_cases hf : conf G f = 0 <;> simp [hf]
  have key' : (∑ f, if conf G f = 2 then (conf G f : ℝ) * (conf G f - 1) else 0) +
      ∑ f, (if conf G f + 2 = 2 then -(((n : ℝ) - conf G f) * (n - conf G f - 1)) else 0) ≤ 0 := key
  rw [h1, h2] at key'
  linarith

/-- `H2` implies the same inequality. -/
lemma of_H2 (h : H2) (hn : 2 ≤ n) (hd : 2 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hG : ∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ d)
    (hi : ∀ i x y, ¬ G.Adj (i, x) (i, y)) :
    (cnt G 2 : ℝ) * 2 ≤ cnt G 0 * (n * (n - 1)) := by
  classical
  let D : (Fin n → Fin (2 * d)) → ℕ := fun f => ∑ i, ∑ y, (nb G f i (f i) - nb G f i y) ^ 2
  have key := sum_two_nonpos (fun f => conf G f)
    (fun f => (d : ℝ) * (conf G f * (conf G f - 1)) - (n - 1) * D f)
    (by
      intro f hf
      have h0 : ∀ i, nb G f i (f i) = 0 := fun i => by
        have := two_mul_nb_le (G := G) (f := f) i
        omega
      simp [hf, D, h0]) (fun f hf => absurd hf conf_ne_one) (by
      intro t h0 h1
      have := h n d hn hd G hG hi t h0 h1
      have hK (f : Fin n → Fin (2 * d)) : (univ.filter fun p : Fin n × Fin n =>
          p.1 ≠ p.2 ∧ G.Adj (p.1, f p.1) (p.2, f p.2)).card = conf G f := by
        unfold conf; congr
      have hR (f : Fin n → Fin (2 * d)) (i : Fin n) (y : Fin (2 * d)) :
          (univ.filter fun j : Fin n => i ≠ j ∧ G.Adj (i, y) (j, f j)).card = nb G f i y := by
        unfold nb; congr
      simp only [hK, hR] at this
      rw [mul_sum, mul_sum, ← sub_nonpos, ← sum_sub_distrib] at this
      refine le_trans (le_of_eq (sum_congr rfl fun f _ => ?_)) this
      simp only [D]
      push_cast
      ring)
  have h1 : ∑ f, (if conf G f = 2 then
      (d : ℝ) * (conf G f * (conf G f - 1)) - (n - 1) * D f else 0) =
      cnt G 2 * (d * 2) - (n - 1) * ((∑ f, if conf G f = 2 then D f else 0 : ℕ) : ℝ) := by
    rw [← sum_ite_conf]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · rw [hf]; norm_num
    · simp
  rw [h1] at key
  have h2 : ((∑ f, if conf G f = 2 then D f else 0 : ℕ) : ℝ) ≤ cnt G 0 * (n * d) := by
    exact_mod_cast sum_drop_le G hG
  have hn' : (0 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h3 := mul_le_mul_of_nonneg_left h2 hn'
  refine le_of_mul_le_mul_left ?_ hd'
  linarith

end Coefficients

/-! ### Transport to `Fin n × Fin (2 * d)` -/

section Transport

variable {I L I' L' : Type} [Fintype I] [Fintype L] [Fintype I'] [Fintype L']

lemma cnt_transport (G : SimpleGraph (I × L)) (a : I' ≃ I) (b : L' ≃ L) (k : ℕ) :
    cnt (G.comap (a.prodCongr b)) k = cnt G k := by
  classical
  refine Nat.card_congr ((a.arrowCongr b).subtypeEquiv fun f => ?_)
  suffices conf (G.comap (a.prodCongr b)) f = conf G (a.arrowCongr b f) by rw [this]
  refine card_equiv (a.prodCongr a) fun p => ?_
  simp only [mem_filter, mem_univ, true_and, SimpleGraph.comap_adj, Equiv.prodCongr_apply,
    Prod.map, Equiv.arrowCongr_apply, Function.comp, Equiv.symm_apply_apply, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]

lemma degree_le_of_cover {V : Type} [Fintype V] {k : ℕ} (G : SimpleGraph V) (v : V)
    (φ : Fin k → V) (h : ∀ w, G.Adj v w → ∃ m, φ m = w) :
    OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ k := by
  classical
  calc _ ≤ (univ.image φ).card := card_le_card fun w hw => by
        obtain ⟨m, hm⟩ := h w (mem_filter.1 hw).2
        exact mem_image.2 ⟨m, mem_univ _, hm⟩
    _ ≤ k := card_image_le.trans (by simp)

end Transport

/-! ### The graph

A label is a pair (half, number below `q + 1`), so `d = q + 1`. The main chain has `c + 1` rows. At
each of its two ends hang `q + 1` hubs, and at each hub two legs, which are chains of `2 * q` rows.
In a chain the half `true` of each row is joined to the half `false` of the next one. -/

abbrev Lab (q : ℕ) := Bool × Fin (q + 1)

abbrev Row (q c : ℕ) :=
  Fin (c + 1) ⊕ ((Bool × Fin (q + 1)) ⊕ (Bool × Fin (q + 1) × Bool × Fin (2 * q)))

variable {q c : ℕ}

/-- The label of a hub that is joined to the main chain. -/
abbrev root : Lab q := (false, 0)

/-- The end of the main chain whose free half is `s`. -/
def tip (c : ℕ) (s : Bool) : Fin (c + 1) := if s then Fin.last c else 0

/-- The edges, directed away from the start of the main chain or towards the legs. -/
def E : Row q c × Lab q → Row q c × Lab q → Prop
  | (.inl i, x), (.inl j, y) => j.val = i.val + 1 ∧ x.1 = true ∧ y.1 = false
  | (.inl i, x), (.inr (.inl (s, _)), y) => i = tip c s ∧ x.1 = s ∧ y = root
  | (.inr (.inl (s, m)), x), (.inr (.inr (s', m', b, j)), y) =>
      (s = s' ∧ m = m' ∧ x.1 = b) ∧ x ≠ root ∧ j.val = 0 ∧ y.1 = false
  | (.inr (.inr (s, m, b, i)), x), (.inr (.inr (s', m', b', j)), y) =>
      (s = s' ∧ m = m' ∧ b = b') ∧ j.val = i.val + 1 ∧ x.1 = true ∧ y.1 = false
  | _, _ => False

lemma E_irrefl (i : Row q c) (x y : Lab q) : ¬ E (i, x) (i, y) := by
  rcases i with i | ⟨s, m⟩ | ⟨s, m, b, i⟩ <;> simp [E]

/-- The graph. -/
def gr (q c : ℕ) : SimpleGraph (Row q c × Lab q) where
  Adj v w := E v w ∨ E w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim (E_irrefl v.1 v.2 v.2) (E_irrefl v.1 v.2 v.2)⟩

lemma gr_cover (hc : 0 < c) (hq : 0 < q) (v : Row q c × Lab q) :
    ∃ φ : Fin (q + 1) → Row q c × Lab q, ∀ w, (gr q c).Adj v w → ∃ m, φ m = w := by
  obtain ⟨i | ⟨s, m⟩ | ⟨s, m, b, i⟩, ⟨h, x⟩⟩ := v
  · cases h
    · by_cases hi : i.val = 0
      · refine ⟨fun m => (.inr (.inl (false, m)), root), ?_⟩
        rintro ⟨j | ⟨s', m'⟩ | ⟨s', m', b', j⟩, ⟨h', y⟩⟩ (hw | hw) <;>
          simp_all [E, tip]
      · refine ⟨fun m => (.inl ⟨i.val - 1, by omega⟩, (true, m)), ?_⟩
        rintro ⟨j | ⟨s', m'⟩ | ⟨s', m', b', j⟩, ⟨h', y⟩⟩ (hw | hw) <;>
          simp_all [E, tip]
    · by_cases hi : i.val = c
      · refine ⟨fun m => (.inr (.inl (true, m)), root), ?_⟩
        rintro ⟨j | ⟨s', m'⟩ | ⟨s', m', b', j⟩, ⟨h', y⟩⟩ (hw | hw) <;>
          simp_all [E, tip]
        omega
      · refine ⟨fun m => (.inl ⟨i.val + 1, by omega⟩, (false, m)), ?_⟩
        rintro ⟨j | ⟨s', m'⟩ | ⟨s', m', b', j⟩, ⟨h', y⟩⟩ (hw | hw) <;>
          simp_all [E, tip]
        · exact Fin.ext hw.1.symm
        · exact hi (by simp [hw.1, hw.2.1])
  · by_cases hx : ((h, x) : Lab q) = root
    · refine ⟨fun m => (.inl (tip c s), (s, m)), ?_⟩
      rintro ⟨j | ⟨s', m'⟩ | ⟨s', m', b', j⟩, ⟨h', y⟩⟩ (hw | hw) <;>
          simp_all [E, tip]
    · refine ⟨fun k => (.inr (.inr (s, m, h, ⟨0, by omega⟩)), (false, k)), ?_⟩
      rintro ⟨j | ⟨s', m'⟩ | ⟨s', m', b', j⟩, ⟨h', y⟩⟩ (hw | hw) <;>
          simp_all [E, tip]
      exact Fin.ext hw.2.1.symm
  · cases h
    · by_cases hi : i.val = 0
      · refine ⟨fun k => (.inr (.inl (s, m)), (b, k)), ?_⟩
        rintro ⟨j | ⟨s', m'⟩ | ⟨s', m', b', j⟩, ⟨h', y⟩⟩ (hw | hw) <;> simp_all [E]
      · refine ⟨fun k => (.inr (.inr (s, m, b, ⟨i.val - 1, by omega⟩)), (true, k)), ?_⟩
        rintro ⟨j | ⟨s', m'⟩ | ⟨s', m', b', j⟩, ⟨h', y⟩⟩ (hw | hw) <;> simp_all [E]
    · by_cases hi : i.val + 1 < 2 * q
      · refine ⟨fun k => (.inr (.inr (s, m, b, ⟨i.val + 1, hi⟩)), (false, k)), ?_⟩
        rintro ⟨j | ⟨s', m'⟩ | ⟨s', m', b', j⟩, ⟨h', y⟩⟩ (hw | hw) <;> simp_all [E]
        exact Fin.ext hw.2.1.symm
      · refine ⟨fun _ => (.inl 0, root), ?_⟩
        rintro ⟨j | ⟨s', m'⟩ | ⟨s', m', b', j⟩, ⟨h', y⟩⟩ (hw | hw) <;> simp_all [E]
        omega

/-! ### Legs and hubs -/

/-- A leg without conflict. -/
def LegOk (g : Fin (2 * q) → Lab q) : Prop :=
  ∀ i j, j.val = i.val + 1 → ¬ ((g i).1 = true ∧ (g j).1 = false)

/-- The first row of the leg avoids the half joined to the hub. -/
def LegTop (g : Fin (2 * q) → Lab q) : Prop := ∀ j, j.val = 0 → (g j).1 = true

lemma leg_true {g : Fin (2 * q) → Lab q} (h : LegOk g) (ht : LegTop g) (i : Fin (2 * q)) :
    (g i).1 = true := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact ht _ rfl
  | succ i ih =>
    have := h ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
    simpa [ih] using this

/-- A blocked leg must choose `true` everywhere; a free one can switch at `2 * q + 1` places. -/
lemma leg_card : (2 * q + 1) * Nat.card {g : Fin (2 * q) → Lab q // LegOk g ∧ LegTop g} ≤
    Nat.card {g : Fin (2 * q) → Lab q // LegOk g} := by
  rw [← Nat.card_fin (2 * q + 1), ← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun p => ⟨fun i => (decide (p.1.val ≤ i.val), (p.2.1 i).2), ?_⟩) ?_
  · intro i j hij
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · rintro ⟨p, g, hg⟩ ⟨p', g', hg'⟩ h
    have h := fun i => congrFun (Subtype.ext_iff.1 h) i
    simp only [Prod.mk.injEq, decide_eq_decide] at h
    have hp : p = p' := by
      by_contra hne
      rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e) : p.val ≠ p'.val) with hl | hl
      · have := (h ⟨p.val, by omega⟩).1
        simp only [le_refl, true_iff] at this
        omega
      · have := (h ⟨p'.val, by omega⟩).1
        simp only [le_refl, iff_true] at this
        omega
    have hgg : g = g' := by
      funext i
      exact Prod.ext ((leg_true hg.1 hg.2 i).trans (leg_true hg'.1 hg'.2 i).symm) (h i).2
    subst hp hgg
    rfl

/-- A hub with its two legs. -/
abbrev Hub (q : ℕ) := Lab q × (Bool → Fin (2 * q) → Lab q)

/-- No conflict at the hub or below; `h` says that the end of the main chain blocks `root`. -/
def HubOk (h : Bool) (t : Hub q) : Prop :=
  (h = true → t.1 ≠ root) ∧ ∀ b, LegOk (t.2 b) ∧ (t.1.1 = b → t.1 ≠ root → LegTop (t.2 b))

/-- The number of such choices. -/
noncomputable def hub (q : ℕ) (h : Bool) : ℕ := Nat.card {t : Hub q // HubOk h t}

lemma hub_eq (h : Bool) :
    hub q h = ∑ x : Lab q, Nat.card {l : Bool → Fin (2 * q) → Lab q // HubOk h (x, l)} := by
  rw [hub, Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x l => HubOk h (x, l)),
    Nat.card_sigma]

lemma legs_card (P : Bool → (Fin (2 * q) → Lab q) → Prop) :
    Nat.card {l : Bool → Fin (2 * q) → Lab q // ∀ b, P b (l b)} =
      Nat.card {g // P true g} * Nat.card {g // P false g} := by
  rw [Nat.card_congr Equiv.subtypePiEquivPi, Nat.card_pi, Fintype.prod_bool]

/-- Blocking `root` costs a factor of at least 2. -/
lemma hub_two : 2 * hub q true ≤ hub q false := by
  classical
  set C := Nat.card {g : Fin (2 * q) → Lab q // LegOk g} with hC
  set D := Nat.card {g : Fin (2 * q) → Lab q // LegOk g ∧ LegTop g} with hD
  have hCD : (2 * q + 1) * D ≤ C := leg_card
  have h1 : Nat.card {l : Bool → Fin (2 * q) → Lab q // HubOk false (root, l)} = C * C := by
    rw [← legs_card fun _ g => LegOk g]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun l => by simp [HubOk])
  have h2 : Nat.card {l : Bool → Fin (2 * q) → Lab q // HubOk true (root, l)} = 0 := by
    have : IsEmpty {l : Bool → Fin (2 * q) → Lab q // HubOk true (root, l)} :=
      ⟨fun l => l.2.1 rfl rfl⟩
    exact Nat.card_of_isEmpty
  have h3 (h : Bool) (x : Lab q) (hx : x ≠ root) :
      Nat.card {l : Bool → Fin (2 * q) → Lab q // HubOk h (x, l)} = C * D := by
    have : Nat.card {l : Bool → Fin (2 * q) → Lab q // HubOk h (x, l)} =
        Nat.card {l : Bool → Fin (2 * q) → Lab q //
          ∀ b, LegOk (l b) ∧ (x.1 = b → LegTop (l b))} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun l => by simp [HubOk, hx])
    rw [this, legs_card fun b g => LegOk g ∧ (x.1 = b → LegTop g)]
    cases hb : x.1 <;> simp [hC, hD, mul_comm]
  have h4 (h : Bool) : ∑ x ∈ univ.erase (root : Lab q),
      Nat.card {l : Bool → Fin (2 * q) → Lab q // HubOk h (x, l)} = (2 * q + 1) * (C * D) := by
    rw [sum_congr rfl fun x hx => h3 h x (ne_of_mem_erase hx), sum_const,
      card_erase_of_mem (mem_univ _), smul_eq_mul]
    congr 1
    simp
    omega
  rw [hub_eq, hub_eq, ← add_sum_erase _ _ (mem_univ (root : Lab q)),
    ← add_sum_erase _ _ (mem_univ (root : Lab q)), h1, h2, h4, h4]
  nlinarith [Nat.mul_le_mul_left C hCD]

lemma hub_pos : 0 < hub q false := by
  have : Nonempty {t : Hub q // HubOk false t} :=
    ⟨⟨(root, fun _ _ => (true, 0)), by simp [HubOk, LegOk, LegTop]⟩⟩
  exact Nat.card_pos

/-! ### All choices -/

/-- The choice put together from the main chain and the hubs. -/
def mk (u : Fin (c + 1) → Lab q) (A : Bool → Fin (q + 1) → Hub q) : Row q c → Lab q
  | .inl i => u i
  | .inr (.inl (s, m)) => (A s m).1
  | .inr (.inr (s, m, b, j)) => (A s m).2 b j

lemma mk_surj (f : Row q c → Lab q) : ∃ u A, f = mk u A :=
  ⟨fun i => f (.inl i),
    fun s m => (f (.inr (.inl (s, m))), fun b j => f (.inr (.inr (s, m, b, j)))),
    by funext r; rcases r with i | ⟨s, m⟩ | ⟨s, m, b, j⟩ <;> rfl⟩

lemma mk_inj {u u' : Fin (c + 1) → Lab q} {A A' : Bool → Fin (q + 1) → Hub q}
    (h : mk u A = mk u' A') : u = u' ∧ A = A' := by
  refine ⟨funext fun i => congrFun h (.inl i), ?_⟩
  funext s m
  exact Prod.ext (congrFun h (.inr (.inl (s, m))))
    (funext fun b => funext fun j => congrFun h (.inr (.inr (s, m, b, j))))

/-- Hubs without conflict have no conflicts apart from those in the main chain. -/
lemma E_mk {u : Fin (c + 1) → Lab q} {A : Bool → Fin (q + 1) → Hub q}
    (hA : ∀ s m, HubOk ((u (tip c s)).1 == s) (A s m)) {r r' : Row q c}
    (h : E (r, mk u A r) (r', mk u A r')) :
    ∃ i j : Fin (c + 1), r = .inl i ∧ r' = .inl j ∧ j.val = i.val + 1 ∧
      (u i).1 = true ∧ (u j).1 = false := by
  rcases r with i | ⟨s, m⟩ | ⟨s, m, b, i⟩ <;> rcases r' with j | ⟨s', m'⟩ | ⟨s', m', b', j⟩ <;>
    simp only [E, mk] at h
  · exact ⟨i, j, rfl, rfl, h⟩
  · obtain ⟨rfl, h1, h2⟩ := h
    exact absurd h2 ((hA s' m').1 (by simp [h1]))
  · obtain ⟨⟨rfl, rfl, h1⟩, h2, h3, h4⟩ := h
    have := ((hA s m).2 b').2 h1 h2 j h3
    simp [this] at h4
  · obtain ⟨⟨rfl, rfl, rfl⟩, h2, h3⟩ := h
    exact absurd h3 (((hA s m).2 b).1 i j h2)

lemma hubOk_of_conf {u : Fin (c + 1) → Lab q} {A : Bool → Fin (q + 1) → Hub q}
    (h : ∀ r r', ¬ E (r, mk u A r) (r', mk u A r')) (s : Bool) (m : Fin (q + 1)) :
    HubOk ((u (tip c s)).1 == s) (A s m) := by
  refine ⟨fun h1 h2 => h (.inl (tip c s)) (.inr (.inl (s, m)))
      ⟨rfl, (by simpa using h1 : (u (tip c s)).1 = s), h2⟩,
    fun b => ⟨fun i j hij hg => h (.inr (.inr (s, m, b, i))) (.inr (.inr (s, m, b, j)))
      ⟨⟨rfl, rfl, rfl⟩, hij, hg⟩, fun hb hr j hj => ?_⟩⟩
  by_contra hf
  exact h (.inr (.inl (s, m))) (.inr (.inr (s, m, b, j)))
    ⟨⟨rfl, rfl, hb⟩, hr, hj, (by simpa using hf : ((A s m).2 b j).1 = false)⟩

/-- Many choices with one conflict: the main chain switches from `true` to `false`. -/
lemma cnt_two_ge :
    c * (q + 1) ^ (c + 1) * (hub q false ^ (q + 1)) ^ 2 ≤ cnt (gr q c) 2 := by
  classical
  have hcard : Nat.card (Fin c × (Fin (c + 1) → Fin (q + 1)) ×
      (Bool → Fin (q + 1) → {t : Hub q // HubOk false t})) =
      c * (q + 1) ^ (c + 1) * (hub q false ^ (q + 1)) ^ 2 := by
    simp [hub, mul_assoc]
  rw [← hcard]
  let U (p : Fin c) (e : Fin (c + 1) → Fin (q + 1)) : Fin (c + 1) → Lab q :=
    fun i => (decide (i.val ≤ p.val), e i)
  refine Nat.card_le_card_of_injective
    (fun p => ⟨mk (U p.1 p.2.1) fun s m => (p.2.2 s m).1, ?_⟩) ?_
  · obtain ⟨p, e, A⟩ := p
    have hA : ∀ s m, HubOk ((U p e (tip c s)).1 == s) (A s m).1 := by
      intro s m
      have : ((U p e (tip c s)).1 == s) = false := by
        cases s <;> simp [U, tip]
      rw [this]
      exact (A s m).2
    have hE (r r' : Row q c) : E (r, mk (U p e) (fun s m => (A s m).1) r)
        (r', mk (U p e) (fun s m => (A s m).1) r') ↔
        r = .inl p.castSucc ∧ r' = .inl p.succ := by
      constructor
      · intro h
        obtain ⟨i, j, rfl, rfl, h1, h2, h3⟩ := E_mk hA h
        simp only [U, decide_eq_true_eq, decide_eq_false_iff_not] at h2 h3
        simp only [Sum.inl.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        omega
      · rintro ⟨rfl, rfl⟩
        simp [E, mk, U]
    have hne : (Sum.inl p.castSucc : Row q c) ≠ .inl p.succ := by
      simp [Fin.ext_iff]
    unfold conf
    rw [card_eq_two]
    refine ⟨(.inl p.castSucc, .inl p.succ), (.inl p.succ, .inl p.castSucc), by simp [hne], ?_⟩
    ext ⟨r, r'⟩
    simp only [gr, hE, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h | h⟩
      exacts [.inl h, .inr h.symm]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [⟨hne, .inl ⟨rfl, rfl⟩⟩, ⟨hne.symm, .inr ⟨rfl, rfl⟩⟩]
  · rintro ⟨p, e, A⟩ ⟨p', e', A'⟩ h
    obtain ⟨h1, h2⟩ := mk_inj (Subtype.ext_iff.1 h)
    have h1 := fun i => congrFun h1 i
    simp only [U, Prod.mk.injEq, decide_eq_decide] at h1
    have hp : p = p' := by
      have a := (h1 p.castSucc).1
      have b := (h1 p'.castSucc).1
      simp only [Fin.val_castSucc] at a b
      exact Fin.ext (by omega)
    have he : e = e' := funext fun i => (h1 i).2
    have hA : A = A' := by
      funext s m
      exact Subtype.ext (congrFun (congrFun h2 s) m)
    rw [hp, he, hA]

/-- A main chain without conflict switches from `false` to `true` at some place `p`. -/
lemma threshold (u : Fin (c + 1) → Lab q)
    (h : ∀ i j : Fin (c + 1), j.val = i.val + 1 → ¬ ((u i).1 = true ∧ (u j).1 = false)) :
    ∃ p : Fin (c + 2), ∀ i, (u i).1 = decide (p.val ≤ i.val) := by
  classical
  by_cases he : ∃ i : ℕ, ∃ hi : i < c + 1, (u ⟨i, hi⟩).1 = true
  · obtain ⟨hp, hu⟩ := Nat.find_spec he
    refine ⟨⟨Nat.find he, by omega⟩, fun ⟨i, hi⟩ => ?_⟩
    by_cases hl : Nat.find he ≤ i
    · simp only [hl, decide_true]
      induction i, hl using Nat.le_induction with
      | base => exact hu
      | succ i _ ih => simpa [ih (by omega)] using h ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
    · have := Nat.find_min he (not_le.1 hl)
      simp only [hl, decide_false]
      by_contra hn
      exact this ⟨hi, by simpa using hn⟩
  · refine ⟨Fin.last _, fun ⟨i, hi⟩ => ?_⟩
    have h1 : ¬ c + 1 ≤ i := by omega
    simp only [Fin.val_last, h1, decide_false]
    by_contra hn
    exact he ⟨i, hi, by simpa using hn⟩

/-- Few choices without conflict: a switch inside the main chain blocks the hubs at both ends. -/
lemma cnt_zero_le :
    cnt (gr q c) 0 ≤ (q + 1) ^ (c + 1) *
      (2 * (hub q false ^ (q + 1) * hub q true ^ (q + 1)) + c * (hub q true ^ (q + 1)) ^ 2) := by
  classical
  let H (p : Fin (c + 2)) (s : Bool) : Bool := decide (p.val ≤ (tip c s).val) == s
  let X := Σ p : Fin (c + 2), (Fin (c + 1) → Fin (q + 1)) ×
    ((s : Bool) → Fin (q + 1) → {t : Hub q // HubOk (H p s) t})
  let F : X → (Row q c → Lab q) := fun x =>
    mk (fun i => (decide (x.1.val ≤ i.val), x.2.1 i)) fun s m => (x.2.2 s m).1
  have hF : ∀ f : {f : Row q c → Lab q // conf (gr q c) f = 0}, ∃ x, F x = f.1 := by
    rintro ⟨f, hf⟩
    obtain ⟨u, A, rfl⟩ := mk_surj f
    have h0 : ∀ r r', ¬ E (r, mk u A r) (r', mk u A r') := fun r r' h => by
      by_cases hr : r = r'
      · subst hr
        exact E_irrefl _ _ _ h
      · exact conf_eq_zero.1 hf r r' hr (.inl h)
    obtain ⟨p, hp⟩ := threshold u fun i j hij h => h0 (.inl i) (.inl j) ⟨hij, h⟩
    refine ⟨⟨p, fun i => (u i).2, fun s m => ⟨A s m, ?_⟩⟩, ?_⟩
    · have := hubOk_of_conf h0 s m
      rwa [hp] at this
    · simp only [F]
      congr 1
      funext i
      rw [← hp]
  choose x hx using hF
  have h1 : cnt (gr q c) 0 ≤ Nat.card X := Nat.card_le_card_of_injective x fun f g h =>
    Subtype.ext (by rw [← hx f, ← hx g, h])
  have h2 : Nat.card X = ∑ p : Fin (c + 2), (q + 1) ^ (c + 1) *
      (hub q (H p true) ^ (q + 1) * hub q (H p false) ^ (q + 1)) := by
    simp only [X]
    rw [Nat.card_sigma]
    refine sum_congr rfl fun p _ => ?_
    rw [Nat.card_prod, Nat.card_pi, Nat.card_pi, Fintype.prod_bool]
    simp [hub]
  have h3 : H 0 true = true ∧ H 0 false = false := by simp [H]
  have h4 : H (Fin.last c).succ true = false ∧ H (Fin.last c).succ false = true := by
    simp [H, tip]
  have h5 (p : Fin c) : H p.castSucc.succ true = true ∧ H p.castSucc.succ false = true := by
    simp [H, tip]
  rw [h2, ← mul_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc] at h1
  simp only [h3, h4, h5, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  refine h1.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  ring

/-! ### The numbers: `q = 15`, `c = 2000` -/

lemma card_row : Fintype.card (Row 15 2000) = 3953 := by
  simp [Row]

lemma card_lab : Fintype.card (Lab 15) = 2 * 16 := by
  simp [Lab]

lemma ratio : 3953 * 3952 * cnt (gr 15 2000) 0 < 2 * cnt (gr 15 2000) 2 := by
  have h1 := cnt_two_ge (q := 15) (c := 2000)
  have h0 := cnt_zero_le (q := 15) (c := 2000)
  have hX : 0 < hub 15 false ^ (15 + 1) := pow_pos hub_pos _
  have hY : 65536 * hub 15 true ^ (15 + 1) ≤ hub 15 false ^ (15 + 1) := by
    have := Nat.pow_le_pow_left (hub_two (q := 15)) (15 + 1)
    rw [mul_pow] at this
    norm_num at this ⊢
    exact this
  have hM : 0 < (15 + 1) ^ (2000 + 1) := pow_pos (by norm_num) _
  generalize hub 15 false ^ (15 + 1) = X at *
  generalize hub 15 true ^ (15 + 1) = Y at *
  generalize (15 + 1) ^ (2000 + 1) = M at *
  have h2 : 3953 * 3952 * (2 * (X * Y) + 2000 * Y ^ 2) < 2 * (2000 * X ^ 2) := by
    have a := Nat.mul_le_mul_left X hY
    have b := Nat.mul_le_mul_right Y hY
    have e := Nat.mul_pos hX hX
    nlinarith
  calc _ ≤ 3953 * 3952 * (M * (2 * (X * Y) + 2000 * Y ^ 2)) := Nat.mul_le_mul_left _ h0
    _ = M * (3953 * 3952 * (2 * (X * Y) + 2000 * Y ^ 2)) := by ring
    _ < M * (2 * (2000 * X ^ 2)) := Nat.mul_lt_mul_of_pos_left h2 hM
    _ = 2 * (2000 * M * X ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h1

/-- A graph with 3953 rows and `d = 16` whose coefficients of `t ^ 2` contradict both. -/
lemma counterexample : ∃ G : SimpleGraph (Fin 3953 × Fin (2 * 16)),
    (∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ 16) ∧
    (∀ i x y, ¬ G.Adj (i, x) (i, y)) ∧ 3953 * 3952 * cnt G 0 < 2 * cnt G 2 := by
  let a : Fin 3953 ≃ Row 15 2000 := (Fintype.equivFinOfCardEq card_row).symm
  let b : Fin (2 * 16) ≃ Lab 15 := (Fintype.equivFinOfCardEq card_lab).symm
  refine ⟨(gr 15 2000).comap (a.prodCongr b), fun v => ?_, fun i x y h => ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := gr_cover (by norm_num) (by norm_num) (a.prodCongr b v)
    refine degree_le_of_cover _ v (fun m => (a.prodCongr b).symm (φ m)) fun w hw => ?_
    obtain ⟨m, hm⟩ := hφ _ hw
    exact ⟨m, by rw [hm, Equiv.symm_apply_apply]⟩
  · exact h.elim (E_irrefl _ _ _) (E_irrefl _ _ _)
  · rw [cnt_transport, cnt_transport]
    exact ratio

theorem not_secondCondition : ¬ SecondCondition := by
  intro h
  obtain ⟨G, hG, hi, hr⟩ := counterexample
  have := of_second h (by norm_num) (by norm_num) G hG hi
  have hr' : (3953 * 3952 * cnt G 0 : ℝ) < 2 * cnt G 2 := by exact_mod_cast hr
  push_cast at this
  linarith

theorem not_H2 : ¬ H2 := by
  intro h
  obtain ⟨G, hG, hi, hr⟩ := counterexample
  have := of_H2 h (by norm_num) (by norm_num) G hG hi
  have hr' : (3953 * 3952 * cnt G 0 : ℝ) < 2 * cnt G 2 := by exact_mod_cast hr
  push_cast at this
  linarith

end OMA.NotH2

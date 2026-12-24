module

public import OMAStatements.S_independent_transversals_count_at_twice_maximum_degree
public import Mathlib

@[expose] public section

namespace OMA.R_independent_transversals_count_at_twice_maximum_degree_R1

open Finset

/-- Case `d = 1` on graphs with no edges inside any part (for `n ≥ 2`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ G : SimpleGraph (Fin n × Fin 2),
      (∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ 1) →
      (∀ i x y, ¬ G.Adj (i, x) (i, y)) →
      2 ≤ OMA.S_independent_transversals_count_at_twice_maximum_degree.transversalCount n 1 G

/-- Weighted switching Downhill inequality for `n ≥ 2`, `d ≥ 2`, and no intra-part edges.
Sharp on the tight single cycle of blocks (Cameron-Lyons, weighted switching reduction). -/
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

section Helpers

private noncomputable def entry (n k : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) - k) * t ^ k + (k : ℝ) * t ^ (k - 1)

private noncomputable def slope (n k : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) - k) * ((k : ℝ) * t ^ (k - 1)) + (k : ℝ) * (((k - 1 : ℕ) : ℝ) * t ^ (k - 1 - 1))

private lemma entry_has (n k : ℕ) (t : ℝ) :
    HasDerivAt (entry n k) (slope n k t) t :=
  ((hasDerivAt_pow k t).const_mul _).add ((hasDerivAt_pow (k - 1) t).const_mul _)

private lemma entry_id (n k : ℕ) (t : ℝ) :
    t ^ 2 * ((1 + t) * slope n k t - ((n : ℝ) - 1) * entry n k t) =
      (k * ((k : ℝ) - 1) - t ^ 2 * ((n : ℝ) - k) * ((n : ℝ) - k - 1)) * t ^ k := by
  unfold entry slope
  match k with
  | 0 => simp; ring
  | 1 => simp; ring
  | k + 2 =>
    simp only [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat, pow_succ]
    ring

private noncomputable def transform (n : ℕ) {α : Type} [Fintype α] (K : α → ℕ) (t : ℝ) : ℝ :=
  (∑ x, entry n (K x) t) / (1 + t) ^ (n - 1)

private def SignCondition {α : Type} [Fintype α] (n : ℕ) (K : α → ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 →
  (∑ x, (((K x) : ℝ) * (K x - (1 : ℝ)) - t ^ 2 * ((n : ℝ) - K x) * ((n : ℝ) - K x - 1)) * t ^ (K x)) ≤ 0

private lemma slope_nonpos {α : Type} [Fintype α] {n : ℕ} {K : α → ℕ}
    {t : ℝ} (ht : 0 < t) (lt : t < 1) (sgn : SignCondition n K) :
    (1 + t) * (∑ x, slope n (K x) t) - ((n : ℝ) - 1) * (∑ x, entry n (K x) t) ≤ 0 := by
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos ht)).mp
  rw [mul_zero]
  rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  simp_rw [entry_id]
  exact sgn t ht lt

private lemma trans_deriv {α : Type} [Fintype α] {n : ℕ} (hn : 1 ≤ n) (K : α → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (transform n K)
    (((1 + t) * (∑ x, slope n (K x) t) - ((n : ℝ) - 1) * (∑ x, entry n (K x) t)) / (1 + t) ^ n) t := by
  have a : HasDerivAt (fun t => ∑ x, entry n (K x) t) (∑ x, slope n (K x) t) t :=
    HasDerivAt.fun_sum (fun x _ => entry_has _ _ _)
  have p : 0 < 1 + t := by linarith
  have b : HasDerivAt (fun t : ℝ => (1 + t) ^ (n - 1))
      (((n : ℝ) - 1) * (1 + t) ^ (n - 1) / (1 + t)) t := by
    have d := ((hasDerivAt_id' t).const_add 1).pow (n - 1)
    change HasDerivAt _ (((n - 1 : ℕ) : ℝ) * (1 + t) ^ (n - 1 - 1) * 1) t at d
    rw [Nat.cast_sub hn, Nat.cast_one, mul_one] at d
    by_cases u : n = 1
    · subst n
      simpa using (hasDerivAt_const t (1 : ℝ))
    have e : (1 + t) ^ (n - 1) = (1 + t) ^ (n - 1 - 1) * (1 + t) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n - 1)]
    rw [e, ← mul_assoc, mul_div_cancel_right₀ _ p.ne']
    exact d
  have d := a.div b (pow_ne_zero _ p.ne')
  convert d using 1 <;> try rfl
  rw [show (1 + t) ^ n = (1 + t) ^ (n - 1) * (1 + t) by rw [← pow_succ, Nat.sub_add_cancel hn]]
  field_simp

private lemma trans_anti {α : Type} [Fintype α] {n : ℕ} {K : α → ℕ}
    (hn : 1 ≤ n) (sgn : SignCondition n K) :
    AntitoneOn (transform n K) (Set.Icc 0 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (f' := fun t => ((1 + t) * (∑ x, slope n (K x) t) -
      ((n : ℝ) - 1) * (∑ x, entry n (K x) t)) / (1 + t) ^ n)
  · exact fun t h => (trans_deriv hn K h.1).continuousAt.continuousWithinAt
  · intro t h
    rw [interior_Icc] at h
    exact (trans_deriv hn K h.1.le).hasDerivWithinAt
  intro t h
  rw [interior_Icc] at h
  exact div_nonpos_of_nonpos_of_nonneg (slope_nonpos h.1 h.2 sgn) (pow_nonneg (by linarith [h.1]) _)

private lemma count_zero {α : Type} [Fintype α] {n : ℕ} {K : α → ℕ}
    (hn : 1 ≤ n) (odd : ∀ x, K x ≠ 1) (sgn : SignCondition n K) :
    Fintype.card α ≤ 2 ^ (n - 1) * (univ.filter (fun x => K x = 0)).card := by
  have cmp := trans_anti hn sgn (Set.left_mem_Icc.mpr (by norm_num))
    (Set.right_mem_Icc.mpr (by norm_num)) (show (0 : ℝ) ≤ 1 by norm_num)
  have a (x : α) : entry n (K x) 1 = (n : ℝ) := by simp [entry]
  have b (x : α) : entry n (K x) 0 = (n : ℝ) * (if K x = 0 then (1 : ℝ) else 0) := by
    by_cases e : K x = 0
    · simp [entry, e]
    have lt : K x - 1 ≠ 0 := by have := odd x; omega
    simp [entry, zero_pow e, zero_pow lt, e]
  unfold transform at cmp
  simp_rw [a, b] at cmp
  rw [sum_const, nsmul_eq_mul, card_univ, ← mul_sum, sum_boole, one_add_one_eq_two, add_zero,
    one_pow, div_one, div_le_iff₀ (by positivity)] at cmp
  have z : (Fintype.card α : ℝ) ≤ 2 ^ (n - 1) * ((univ.filter (fun x => K x = 0)).card : ℝ) := by
    apply (mul_le_mul_iff_of_pos_left (show (0 : ℝ) < n by exact_mod_cast hn)).mp
    linarith
  exact_mod_cast z

private noncomputable def conflicts {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (f : Fin n → Fin (2 * d)) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter (fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ G.Adj (p.1, f p.1) (p.2, f p.2))

private noncomputable def count {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (f : Fin n → Fin (2 * d)) : ℕ := (conflicts G f).card

private lemma count_not_one {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (f : Fin n → Fin (2 * d)) : count G f ≠ 1 := by
  classical
  intro h
  obtain ⟨⟨i, j⟩, e⟩ := card_eq_one.mp h
  have a : (i, j) ∈ conflicts G f := by rw [e]; exact mem_singleton_self _
  have b : i ≠ j ∧ G.Adj (i, f i) (j, f j) := (mem_filter.mp a).2
  have c : (j, i) ∈ conflicts G f := mem_filter.mpr ⟨mem_univ _, b.1.symm, b.2.symm⟩
  rw [e, mem_singleton] at c
  exact b.1 (congrArg Prod.snd c)

private lemma count_zero_iff {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (f : Fin n → Fin (2 * d)) :
    count G f = 0 ↔ ∀ i j : Fin n, i ≠ j → ¬ G.Adj (i, f i) (j, f j) := by
  classical
  simp [count, conflicts, filter_eq_empty_iff]

private lemma transversal_lower {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hn : 1 ≤ n) (sgn : SignCondition n (count G)) :
    2 * d ^ n ≤ OMA.S_independent_transversals_count_at_twice_maximum_degree.transversalCount n d G := by
  classical
  have h := count_zero hn (count_not_one G) sgn
  have e : (univ.filter (fun f => count G f = 0)).card =
      OMA.S_independent_transversals_count_at_twice_maximum_degree.transversalCount n d G := by
    unfold OMA.S_independent_transversals_count_at_twice_maximum_degree.transversalCount
    congr 1
    ext f
    simp only [mem_filter, count_zero_iff]
  rw [e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_pow] at h
  have hn' : (2 : ℕ) ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hn', mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

private noncomputable def link {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (v w : Fin n × Fin (2 * d)) : ℕ := by
  classical
  exact if v.1 ≠ w.1 ∧ G.Adj v w then 1 else 0

private lemma link_symm {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (v w : Fin n × Fin (2 * d)) : link G v w = link G w v := by
  classical
  unfold link
  simp only [ne_comm (a := v.1) (b := w.1), G.adj_comm (u := v) (v := w)]

private noncomputable def row {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (f : Fin n → Fin (2 * d)) (i : Fin n) (y : Fin (2 * d)) : ℕ :=
  ∑ j, link G (i, y) (j, f j)

private lemma row_eq_card {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (f : Fin n → Fin (2 * d)) (i : Fin n) (y : Fin (2 * d)) :
    row G f i y =
      (by classical exact (Finset.univ.filter (fun j : Fin n => i ≠ j ∧ G.Adj (i, y) (j, f j))).card) := by
  classical
  unfold row link
  rw [card_filter]

private lemma count_rows {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (f : Fin n → Fin (2 * d)) : count G f = ∑ i, row G f i (f i) := by
  classical
  unfold count conflicts row link
  rw [card_filter, Fintype.sum_prod_type]

private lemma same_row {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (f : Fin n → Fin (2 * d)) (i : Fin n) (y z : Fin (2 * d)) :
    row G (Function.update f i y) i z = row G f i z := by
  apply sum_congr rfl
  intro j _
  by_cases h : j = i
  · simp [h, link]
  · rw [Function.update_of_ne h]

private lemma total_rows {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (h : ∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ d)
    (f : Fin n → Fin (2 * d)) :
    ∑ i, ∑ y, row G f i y ≤ n * d := by
  classical
  unfold row
  simp_rw [← Fintype.sum_prod_type' (f := fun i y => ∑ j, link G (i, y) (j, f j))]
  rw [sum_comm, show n * d = ∑ _ : Fin n, d by simp]
  apply sum_le_sum
  intro j _
  refine le_trans ?_ (h (j, f j))
  unfold OMA.S_independent_transversals_count_at_twice_maximum_degree.degree
  rw [card_filter]
  apply sum_le_sum
  intro v _
  rw [link_symm]
  unfold link
  split_ifs with a b c <;> simp_all

private lemma count_swap {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (f : Fin n → Fin (2 * d)) (i : Fin n) (y : Fin (2 * d)) :
    count G (Function.update f i y) + 2 * row G f i (f i) =
    count G f + 2 * row G f i y := by
  let a (x : Fin n → Fin (2 * d)) (j k : Fin n) := link G (j, x j) (k, x k)
  let g := Function.update f i y
  have s (x : Fin n → Fin (2 * d)) :
      (∑ j, ∑ k, ((if j = i then a x j k else 0) + (if k = i then a x j k else 0))) =
        2 * row G x i (x i) := by
    simp_rw [sum_add_distrib]
    rw [sum_comm (f := fun j k => if j = i then a x j k else 0)]
    simp only [sum_ite_eq', mem_univ, if_true, two_mul]
    exact congrArg ((∑ k, a x i k) + ·) (sum_congr rfl fun j _ => link_symm G _ _)
  have h (j k : Fin n) :
      a g j k + ((if j = i then a f j k else 0) + (if k = i then a f j k else 0)) =
      a f j k + ((if j = i then a g j k else 0) + (if k = i then a g j k else 0)) := by
    by_cases u : j = i <;> by_cases v : k = i
    · simp [a, u, v, link]
    · simp [u, v, add_comm]
    · simp [u, v, add_comm]
    · simp [a, g, u, v]
  have z := sum_congr (s₁ := univ) rfl (fun j _ =>
    sum_congr (s₁ := univ) rfl (fun k _ => h j k))
  simp_rw [sum_add_distrib (f := a g _) (g := _), sum_add_distrib (f := a f _) (g := _)] at z
  rw [sum_add_distrib, sum_add_distrib (f := fun j => ∑ k, a f j k), s, s] at z
  have w : row G g i (g i) = row G f i y := by simp [g, same_row]
  rw [w] at z
  rw [count_rows, count_rows]
  exact z

private lemma power_bound (m : ℕ) {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    (m : ℝ) * (1 - x) * x ^ m ≤ x * (1 - x ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := mul_le_mul_of_nonneg_right ih lo
    rw [Nat.cast_succ, pow_succ]
    linarith [mul_le_mul_of_nonneg_right
      (pow_le_one₀ lo hi (n := m)) (show 0 ≤ x * (1 - x) by nlinarith)]

private noncomputable def dropTerm (a r s : ℕ) (t : ℝ) : ℝ :=
  (1 - t ^ 2) * ((↑(r - s : ℕ) : ℝ) ^ 2) * t ^ a

private noncomputable def changeTerm (a r s : ℕ) (t : ℝ) : ℝ :=
  t ^ 2 * ((s : ℝ) - r) * t ^ a

private lemma step_down {a b r s : ℕ} {t : ℝ} (l : 0 < t) (u : t < 1)
    (e : b + 2 * r = a + 2 * s) (p : s ≤ r) :
    dropTerm a r s t + dropTerm b s r t ≤ changeTerm a r s t + changeTerm b s r t := by
  let m := r - s
  have ha : a = b + 2 * m := by unfold m; omega
  have eq : (r : ℝ) = s + (m : ℝ) := by exact_mod_cast (show r = s + m by unfold m; omega)
  have h := power_bound m (sq_nonneg t) (by nlinarith)
  have g := mul_le_mul_of_nonneg_right h (show 0 ≤ (m : ℝ) * t ^ b by positivity)
  unfold dropTerm changeTerm
  rw [ha, pow_add, pow_mul, Nat.sub_eq_zero_of_le p, Nat.cast_zero, eq]
  change (1 - t ^ 2) * (m : ℝ) ^ 2 * (t ^ b * (t ^ 2) ^ m) + _ ≤ _
  linarith

private lemma step_both {a b r s : ℕ} {t : ℝ} (l : 0 < t) (u : t < 1)
    (e : b + 2 * r = a + 2 * s) :
    dropTerm a r s t + dropTerm b s r t ≤ changeTerm a r s t + changeTerm b s r t := by
  rcases le_total s r with p | p
  · exact step_down l u e p
  rw [add_comm, add_comm (changeTerm _ _ _ _)]
  exact step_down l u e.symm p

private abbrev Choice (n d : ℕ) := Fin n → Fin (2 * d)

private noncomputable def switch {n d : ℕ} (i : Fin n) : Equiv.Perm (Choice n d × Fin (2 * d)) where
  toFun x := (Function.update x.1 i x.2, x.1 i)
  invFun x := (Function.update x.1 i x.2, x.1 i)
  left_inv x := by simp
  right_inv x := by simp

private noncomputable def contribution {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (t : ℝ) (i : Fin n) (x : Choice n d × Fin (2 * d))
    (g : ℕ → ℕ → ℕ → ℝ → ℝ) : ℝ :=
  g (count G x.1) (row G x.1 i (x.1 i)) (row G x.1 i x.2) t

private lemma paired {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    {t : ℝ} (l : 0 < t) (u : t < 1) (i : Fin n) :
    ∑ x, contribution G t i x dropTerm ≤ ∑ x, contribution G t i x changeTerm := by
  let D := fun x => contribution G t i x dropTerm
  let C := fun x => contribution G t i x changeTerm
  let e : Equiv.Perm (Choice n d × Fin (2 * d)) := switch i
  have h (x : Choice n d × Fin (2 * d)) : D x + D (e x) ≤ C x + C (e x) := by
    simp [D, C, e, switch, contribution, same_row]
    exact step_both l u (count_swap G x.1 i x.2)
  have H := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp e D, Equiv.sum_comp e C] at H
  change ∑ x, D x ≤ ∑ x, C x
  linarith

private noncomputable def drops {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (f : Choice n d) : ℝ :=
  ∑ i, ∑ y, (↑(row G f i (f i) - row G f i y : ℕ) : ℝ) ^ 2

private lemma total_change {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (h : ∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ d)
    {t : ℝ} (l : 0 < t) (f : Choice n d) :
    ∑ i, ∑ y, contribution G t i (f, y) changeTerm ≤
      (d : ℝ) * (t ^ 2 * ((n : ℝ) - 2 * count G f) * t ^ (count G f)) := by
  have H : (∑ i, ∑ y, (row G f i y : ℝ)) ≤ (n : ℝ) * d := by exact_mod_cast total_rows G h f
  simp only [contribution, changeTerm, ← sum_mul, ← mul_sum, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have E : ∑ i, (row G f i (f i) : ℝ) = (count G f : ℝ) := by rw [count_rows]; simp
  rw [E]
  linarith [mul_le_mul_of_nonneg_right H (show 0 ≤ t ^ 2 * t ^ (count G f) by positivity)]

private lemma total_drop {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    {t : ℝ} (f : Choice n d) :
    ∑ i, ∑ y, contribution G t i (f, y) dropTerm =
      (1 - t ^ 2) * (drops G f * t ^ (count G f)) := by
  simp only [contribution, dropTerm, drops, ← sum_mul, ← mul_sum, mul_assoc]

private lemma change_bound {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (h : ∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ d)
    {t : ℝ} (l : 0 < t) (u : t < 1) :
    (1 - t ^ 2) * (∑ f, drops G f * t ^ (count G f)) ≤
      (d : ℝ) * ∑ f, t ^ 2 * ((n : ℝ) - 2 * count G f) * t ^ (count G f) := by
  have H := sum_le_sum (s := univ) fun i _ => paired G l u i
  simp_rw [Fintype.sum_prod_type] at H
  rw [sum_comm, sum_comm (f := fun i f => ∑ y, contribution G t i (f, y) changeTerm)] at H
  simp_rw [total_drop] at H
  rw [mul_sum, mul_sum]
  exact le_trans H (sum_le_sum (fun x _ => total_change G h l x))

private def Downhill {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d))) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 →
    (d : ℝ) * (∑ f, (count G f : ℝ) * ((count G f : ℝ) - 1) * t ^ (count G f)) ≤
      ((n : ℝ) - 1) * (∑ f, drops G f * t ^ (count G f))

private lemma sign_of_downhill {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hn : 1 ≤ n) (hd : 1 ≤ d)
    (h : ∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ d)
    (down : Downhill G) : SignCondition n (count G) := by
  intro t l u
  have A := mul_le_mul_of_nonneg_left (down t l u) (show 0 ≤ 1 - t ^ 2 by nlinarith)
  have B := mul_le_mul_of_nonneg_left (change_bound G h l u)
    (show 0 ≤ (n : ℝ) - 1 by exact sub_nonneg.mpr (by exact_mod_cast hn))
  have e (k : ℕ) :
      ((k : ℝ) * (k - (1 : ℝ)) - t ^ 2 * ((n : ℝ) - k) * ((n : ℝ) - k - 1)) * t ^ k =
      (1 - t ^ 2) * ((k : ℝ) * (k - (1 : ℝ)) * t ^ k) -
      ((n : ℝ) - 1) * (t ^ 2 * ((n : ℝ) - 2 * k) * t ^ k) := by ring
  simp_rw [e, sum_sub_distrib, ← mul_sum]
  apply (mul_le_mul_iff_of_pos_left (show 0 < (d : ℝ) by exact_mod_cast hd)).mp
  linarith

private lemma lower_of_downhill {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hn : 1 ≤ n) (hd : 1 ≤ d)
    (h : ∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v ≤ d)
    (down : Downhill G) :
    2 * d ^ n ≤ OMA.S_independent_transversals_count_at_twice_maximum_degree.transversalCount n d G :=
  transversal_lower G hn (sign_of_downhill G hn hd h down)

private def crossGraph {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d))) :
    SimpleGraph (Fin n × Fin (2 * d)) where
  Adj v w := v.1 ≠ w.1 ∧ G.Adj v w
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma degree_crossGraph_le {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (v : Fin n × Fin (2 * d)) :
    OMA.S_independent_transversals_count_at_twice_maximum_degree.degree (crossGraph G) v ≤
      OMA.S_independent_transversals_count_at_twice_maximum_degree.degree G v := by
  classical
  unfold OMA.S_independent_transversals_count_at_twice_maximum_degree.degree
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact hw.2

private lemma transversalCount_crossGraph {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d))) :
    OMA.S_independent_transversals_count_at_twice_maximum_degree.transversalCount n d (crossGraph G) =
      OMA.S_independent_transversals_count_at_twice_maximum_degree.transversalCount n d G := by
  classical
  unfold OMA.S_independent_transversals_count_at_twice_maximum_degree.transversalCount
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro hf i j hij hadj
  · exact hf i j hij ⟨hij, hadj⟩
  · exact hf i j hij hadj.2

private lemma crossGraph_no_intra {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (i : Fin n) (x y : Fin (2 * d)) :
    ¬ (crossGraph G).Adj (i, x) (i, y) := fun h => h.1 rfl

private lemma transversalCount_one {d : ℕ} (G : SimpleGraph (Fin 1 × Fin (2 * d))) :
    OMA.S_independent_transversals_count_at_twice_maximum_degree.transversalCount 1 d G = 2 * d := by
  classical
  unfold OMA.S_independent_transversals_count_at_twice_maximum_degree.transversalCount
  have h : Finset.univ.filter (fun f : Fin 1 → Fin (2 * d) =>
      ∀ i j : Fin 1, i ≠ j → ¬ G.Adj (i, f i) (j, f j)) = Finset.univ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one]

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_independent_transversals_count_at_twice_maximum_degree.main := by
  intro h1 h2 n d hn hd G hdeg _
  by_cases hn1 : n = 1
  · subst hn1
    rw [transversalCount_one, pow_one]
  have hn2 : 2 ≤ n := by omega
  have hdeg' : ∀ v, OMA.S_independent_transversals_count_at_twice_maximum_degree.degree (crossGraph G) v ≤ d :=
    fun v => le_trans (degree_crossGraph_le G v) (hdeg v)
  rw [← transversalCount_crossGraph G]
  by_cases hd1 : d = 1
  · subst hd1
    simpa only [one_pow, mul_one] using h1 n hn2 (crossGraph G) hdeg' (crossGraph_no_intra G)
  have hd2 : 2 ≤ d := by omega
  apply lower_of_downhill (crossGraph G) hn hd hdeg'
  intro t ht0 ht1
  have hraw := h2 n d hn2 hd2 (crossGraph G) hdeg' (crossGraph_no_intra G) t ht0 ht1
  have hK : ∀ f, count (crossGraph G) f =
      (by classical exact (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ≠ p.2 ∧ (crossGraph G).Adj (p.1, f p.1) (p.2, f p.2))).card) := fun f => by
    unfold count conflicts
    rfl
  have hD : ∀ f, drops (crossGraph G) f =
      ∑ i : Fin n, ∑ y : Fin (2 * d),
        (↑((by classical exact (Finset.univ.filter (fun j : Fin n =>
            i ≠ j ∧ (crossGraph G).Adj (i, f i) (j, f j))).card) -
          (by classical exact (Finset.univ.filter (fun j : Fin n =>
            i ≠ j ∧ (crossGraph G).Adj (i, y) (j, f j))).card) : ℕ) : ℝ) ^ 2 := fun f => by
    unfold drops
    congr 1; ext i; congr 1; ext y
    simp only [row_eq_card]
  have hraw' : (d : ℝ) * (∑ f, (count (crossGraph G) f : ℝ) *
        ((count (crossGraph G) f : ℝ) - 1) * t ^ count (crossGraph G) f) ≤
      ((n : ℝ) - 1) * (∑ f, drops (crossGraph G) f * t ^ count (crossGraph G) f) := by
    convert hraw using 2
    · apply Finset.sum_congr rfl; intro f _; rw [hK f]
    · apply Finset.sum_congr rfl; intro f _; rw [hK f, hD f]
  exact hraw'

end OMA.R_independent_transversals_count_at_twice_maximum_degree_R1

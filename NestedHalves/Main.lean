module

public import NestedHalves.Shift
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# All but a few rows with nested halves

`count_bound`: if all but at most `m` rows split into two halves of `d` labels with nested
neighbourhoods, and the bound for weighted rows holds for at most `m` rows, then there are at least
`2 * d ^ n` independent transversals. The nested rows are removed one by one (`eliminate`), and
`fractional_bound` applies to the rest.
-/

noncomputable section
open Finset
open Transversals (pairProduct)
namespace NestedHalves

/-- The bound for the rows that remain. -/
theorem bound_on_rows {R : Type} [Fintype R] [LinearOrder R] {L : R → Type} [∀ r, Fintype (L r)]
    {w : (Σ r, L r) → ℝ} {t : (Σ r, L r) → (Σ r, L r) → ℝ} (h0 : ∀ v, 0 ≤ w v)
    (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) (ht : Fractional w t) (hr : ∀ u, Rational (t u)) (K : Finset R)
    (hK : RowBound K.card) : 2 / 2 ^ K.card ≤ mean w (free t K) := by
  let e := K.orderEmbOfFin rfl
  let w' : (Σ j, L (e j)) → ℝ := fun v => w ⟨e v.1, v.2⟩
  let t' : (Σ j, L (e j)) → (Σ j, L (e j)) → ℝ := fun u v => t ⟨e u.1, u.2⟩ ⟨e v.1, v.2⟩
  have ht' : Fractional w' t' := by
    refine ⟨fun _ _ => ht.symm _ _, fun _ _ => ht.nonneg _ _, fun _ _ => ht.le_one _ _,
      fun u v h => ht.row _ _ (congrArg e h), fun u => le_trans ?_ (ht.degree ⟨e u.1, u.2⟩)⟩
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine (sum_map univ e.toEmbedding
      fun r => ∑ a, w ⟨r, a⟩ * t ⟨e u.1, u.2⟩ ⟨r, a⟩).symm.trans_le ?_
    exact sum_le_univ_sum_of_nonneg fun r =>
      sum_nonneg fun a _ => mul_nonneg (h0 _) (ht.nonneg _ _)
  obtain ⟨N, hN, m, hm⟩ := exists_denominator
    (f := fun p : (Σ j, L (e j)) × (Σ j, L (e j)) => t' p.1 p.2) (fun p => hr _ _)
    (fun p => ht'.nonneg _ _) fun p => ht'.le_one _ _
  have : NeZero N := ⟨hN.ne'⟩
  have h := fractional_bound (m := fun u v => m (u, v)) hK (fun v => h0 _) (fun j => h1 _) ht'
    fun u v => hm (u, v)
  rw [← mean_comp h1 e.injective] at h
  refine h.trans_eq (congrArg _ (funext fun x => ?_))
  unfold free
  conv_rhs => rw [← map_orderEmbOfFin_univ K rfl]
  simp only [pairProduct, prod_filter, prod_map, RelEmbedding.coe_toEmbedding,
    OrderEmbedding.lt_iff_lt]
  rfl

open scoped Classical in
theorem count_bound_aux {R : Type} [Fintype R] [LinearOrder R] [Nonempty R] {L : R → Type}
    [∀ r, Fintype (L r)] {m : ℕ} (hm : 1 ≤ m) (bound : ∀ k, 1 ≤ k → k ≤ m → RowBound k)
    (G : SimpleGraph (Σ r, L r)) (d : ℕ) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (K : Finset R) (hK : K.card ≤ m) (A : ∀ r, Set (L r)) (half : ∀ r ∉ K, (A r).ncard = d)
    (nested : ∀ r ∉ K, ∀ a b : L r, (a ∈ A r ↔ b ∈ A r) →
      {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ∨
        {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u}) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [zero_pow Fintype.card_ne_zero, mul_zero]
    exact Nat.zero_le _
  have d0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  -- enlarge the set of exceptional rows
  obtain ⟨K', hKK, hK'⟩ : ∃ K', K ⊆ K' ∧ K'.card = min m (Fintype.card R) :=
    exists_superset_card_eq (le_min hK (card_le_univ K)) (min_le_right _ _)
  have hb : RowBound K'.card :=
    bound _ (hK' ▸ le_min hm Fintype.card_pos) (hK' ▸ min_le_left _ _)
  let w : (Σ r, L r) → ℝ := fun _ => 1 / (2 * d)
  let t : (Σ r, L r) → (Σ r, L r) → ℝ := fun u v => if v.1 ≠ u.1 ∧ G.Adj u v then 1 else 0
  have h0 : ∀ v, 0 ≤ w v := fun _ => by positivity
  have h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1 := fun r => by
    rw [sum_const, card_univ, rows, nsmul_eq_mul]
    push_cast
    field_simp
  have ht : Fractional w t := by
    refine ⟨fun u v => if_congr ?_ rfl rfl, fun u v => ?_, fun u v => ?_,
      fun u v h => ite_eq_right fun h' => h'.1 h.symm, fun u => ?_⟩
    · rw [ne_comm, SimpleGraph.adj_comm]
    · simp only [t]
      split_ifs <;> norm_num
    · simp only [t]
      split_ifs <;> norm_num
    · simp only [w, t]
      rw [← mul_sum, sum_boole]
      have h : ((univ.filter fun v => v.1 ≠ u.1 ∧ G.Adj u v).card : ℝ) ≤ d := by
        have := degree u
        rw [← Set.ncard_coe_finset, coe_filter]
        simpa using this
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
  have rat : ∀ u, Rational (t u) := fun u v => by
    simp only [t]
    split_ifs
    exacts [one_mem _, zero_mem _]
  have ratw : Rational w := fun _ =>
    div_mem (one_mem _) (mul_mem (ofNat_mem _ 2) (natCast_mem _ d))
  have hA : ∀ i ∈ K'ᶜ, ∑ a ∈ (A i).toFinset, w ⟨i, a⟩ = 1 / 2 := fun i hi => by
    rw [sum_const, ← Set.ncard_eq_toFinset_card', half i fun h => mem_compl.mp hi (hKK h),
      nsmul_eq_mul]
    field_simp
  have hn : ∀ i ∈ K'ᶜ, Nested t i (A i).toFinset := by
    intro i hi
    have key : ∀ a b, {u | u.1 ≠ i ∧ G.Adj ⟨i, a⟩ u} ⊆ {u | u.1 ≠ i ∧ G.Adj ⟨i, b⟩ u} →
        ∀ v, t ⟨i, a⟩ v ≤ t ⟨i, b⟩ v := by
      intro a b h v
      simp only [t]
      by_cases h2 : v.1 ≠ i ∧ G.Adj ⟨i, a⟩ v
      · rw [ite_eq_left h2, ite_eq_left (show v.1 ≠ i ∧ G.Adj ⟨i, b⟩ v from h h2)]
      · rw [ite_eq_right h2]
        split_ifs <;> norm_num
    intro a b hab
    rw [Set.mem_toFinset, Set.mem_toFinset] at hab
    exact (nested i (fun h => mem_compl.mp hi (hKK h)) a b hab).imp (key a b) (key b a)
  obtain ⟨t', ht', hr', hle⟩ := eliminate h0 h1 ratw K' K'ᶜ t (disjoint_compl_left) ht rat hA hn
  have h2 := bound_on_rows h0 h1 ht' hr' K' hb
  have h3 : mean w (free t univ) =
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard /
        (2 * d) ^ Fintype.card R := by
    have e : ∀ x, free t univ x =
        if ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩ then 1 else 0 := by
      intro x
      unfold free pairProduct
      split_ifs with h
      · refine prod_eq_one fun i _ => prod_eq_one fun j hj => ?_
        simp only [t]
        rw [ite_eq_right fun h' => h i j h'.1.symm h'.2, sub_zero]
      · push Not at h
        obtain ⟨i, j, hij, h⟩ := h
        have : ∃ i j, i < j ∧ G.Adj ⟨i, x i⟩ ⟨j, x j⟩ := by
          rcases lt_or_gt_of_ne hij with h2 | h2
          exacts [⟨i, j, h2, h⟩, ⟨j, i, h2, h.symm⟩]
        obtain ⟨i, j, hij, h⟩ := this
        refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_filter.mpr ⟨mem_univ j, hij⟩) ?_)
        simp only [t]
        rw [ite_eq_left ⟨hij.ne', h⟩, sub_self]
    unfold mean
    simp only [w, prod_const, card_univ, e, ← mul_sum, sum_boole]
    rw [← Set.ncard_coe_finset, coe_filter]
    simp only [mem_univ, true_and]
    rw [one_div, inv_pow, inv_mul_eq_div]
  rw [union_comm, union_compl, h3] at hle
  have h4 : (1 / 2 : ℝ) ^ K'ᶜ.card * (2 / 2 ^ K'.card) = 2 / 2 ^ Fintype.card R := by
    rw [← card_compl_add_card K', pow_add, one_div, inv_pow]
    field_simp
  have h5 := (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ K'ᶜ.card)).trans hle
  rw [h4, mul_pow, ← div_div, le_div_iff₀ (by positivity), div_mul_eq_mul_div] at h5
  exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp h5

/-- **All but at most `m` rows with nested halves.** -/
theorem count_bound {R : Type} [Fintype R] [Nonempty R] {L : R → Type} [∀ r, Fintype (L r)]
    {m : ℕ} (hm : 1 ≤ m) (bound : ∀ k, 1 ≤ k → k ≤ m → RowBound k)
    (G : SimpleGraph (Σ r, L r)) (d : ℕ) (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (K : Finset R) (hK : K.card ≤ m) (A : ∀ r, Set (L r)) (half : ∀ r ∉ K, (A r).ncard = d)
    (nested : ∀ r ∉ K, ∀ a b : L r, (a ∈ A r ↔ b ∈ A r) →
      {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ∨
        {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u}) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  letI : LinearOrder R := LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective
  count_bound_aux hm bound G d rows degree K hK A half nested

end NestedHalves

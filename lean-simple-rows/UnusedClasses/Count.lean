module

public import NestedHalves.FewRows
public import UnusedClasses.FreeLabels
public import UnusedClasses.Graph
public import UnusedClasses.Nested
public import UnusedClasses.Rooted

/-!
# The numbers of transversals

The results for conflict probabilities, for graphs with `2 * d` labels in every row and for systems
with masses, of sum `2` in every row.
-/

@[expose] public noncomputable section
open Finset NestedHalves
open scoped Classical
namespace UnusedClasses

section Masses

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]
variable {m : (Σ r, L r) → ℝ} {t : (Σ r, L r) → (Σ r, L r) → ℝ}

theorem fractional_masses (symm : ∀ u v, t u v = t v u) (nonneg : ∀ u v, 0 ≤ t u v)
    (le_one : ∀ u v, t u v ≤ 1) (row : ∀ u v, u.1 = v.1 → t u v = 0)
    (degree : ∀ u, ∑ v, m v * t u v ≤ 1) : Fractional (fun v => m v / 2) t where
  symm := symm
  nonneg := nonneg
  le_one := le_one
  row := row
  degree u := by
    simp only [div_mul_eq_mul_div, ← sum_div]
    linarith [degree u]

variable [LinearOrder R]

theorem free_labels_masses (h0 : ∀ v, 0 ≤ m v) (h1 : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (ht : Fractional (fun v => m v / 2) t)
    (clear : ∀ r, 1 / 2 ≤ ∑ a with ∀ v, t ⟨r, a⟩ v = 0, m ⟨r, a⟩) :
    (6 / 5 : ℝ) ^ Fintype.card R ≤ total m t := by
  have h := pow_le_mean_free (fun v => div_nonneg (h0 v) zero_le_two) ht
    (fun r => by rw [← sum_div, h1, div_self two_ne_zero])
    fun r => by rw [← sum_div]; linarith [clear r]
  rw [total_eq]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  rw [← mul_pow]
  norm_num

theorem nested_masses (h0 : ∀ v, 0 ≤ m v) (h1 : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (ht : Fractional (fun v => m v / 2) t)
    (nested : ∀ r, ∀ a b : L r, (∀ v, t ⟨r, a⟩ v ≤ t ⟨r, b⟩ v) ∨ ∀ v, t ⟨r, b⟩ v ≤ t ⟨r, a⟩ v) :
    (2 : ℝ) ^ ((Fintype.card R : ℝ) -
      (∑ i, ∑ j with i < j, ∑ a, ∑ b, m ⟨i, a⟩ * m ⟨j, b⟩ * t ⟨i, a⟩ ⟨j, b⟩) / 2) ≤ total m t := by
  have h := rpow_le_mean_free (fun v => div_nonneg (h0 v) zero_le_two) ht
    (fun r => by rw [← sum_div, h1, div_self two_ne_zero]) nested
  have e : 2 * totalLink (fun v => m v / 2) t =
      (∑ i, ∑ j with i < j, ∑ a, ∑ b, m ⟨i, a⟩ * m ⟨j, b⟩ * t ⟨i, a⟩ ⟨j, b⟩) / 2 := by
    simp only [totalLink, link, load, mul_sum, sum_div]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun a _ =>
      sum_congr rfl fun b _ => by ring
  rw [total_eq, ← e, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Masses

section Graphs

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]
variable {G : SimpleGraph (Σ r, L r)} {d : ℕ}

theorem free_labels_graph [Nonempty R] (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    (clear : ∀ r, d ≤ 2 * #{a : L r | ∀ u, u.1 ≠ r → ¬G.Adj ⟨r, a⟩ u}) :
    (6 * d) ^ Fintype.card R ≤ 5 ^ Fintype.card R * #(transversals G) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  let _ : LinearOrder R := LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective
  have d0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h := pow_le_mean_free (fun _ => by positivity) (fractional_graph hd degree)
    (sum_weight hd rows) fun r => by
      have e : (univ.filter fun a : L r => ∀ v, graphConflict G ⟨r, a⟩ v = 0) =
          univ.filter fun a : L r => ∀ u, u.1 ≠ r → ¬G.Adj ⟨r, a⟩ u := by
        ext a
        simp [graphConflict]
      have h2 : (d : ℝ) ≤ 2 * #{a : L r | ∀ u, u.1 ≠ r → ¬G.Adj ⟨r, a⟩ u} := by
        exact_mod_cast clear r
      rw [e, sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ (by positivity)]
      linarith
  rw [mean_free_graph, le_div_iff₀ (by positivity), ← mul_pow,
    show (3 / 5 * (2 * d) : ℝ) = 6 * d / 5 by ring, div_pow, div_le_iff₀ (by positivity),
    mul_comm (#(transversals G) : ℝ)] at h
  exact_mod_cast h

theorem nested_graph [Nonempty R] (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    (nested : ∀ r, ∀ a b : L r,
      {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ∨
        {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u}) :
    2 ^ Fintype.card R * d ^ (2 * Fintype.card R) ≤ #(transversals G) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  let _ : LinearOrder R := LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective
  have d0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hw : ∀ _v : Σ r, L r, (0 : ℝ) ≤ 1 / (2 * d) := fun _ => by positivity
  have h := rpow_le_mean_free hw (fractional_graph hd degree) (sum_weight hd rows) fun r a b =>
    (nested r a b).imp graphConflict_le graphConflict_le
  have h2 := totalLink_le hw (fractional_graph hd degree) (sum_weight hd rows)
  have h3 : ((1 / 2 : ℝ)) ^ Fintype.card R ≤ mean (fun _ => 1 / (2 * d : ℝ))
      (free (graphConflict G) univ) ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_pos_of_pos two_pos _).le h 2)
    rw [← Real.rpow_mul_natCast zero_le_two, one_div, ← Real.rpow_natCast,
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    push_cast
    linarith
  rw [mean_free_graph, div_pow (#(transversals G) : ℝ), le_div_iff₀ (by positivity), ← pow_mul,
    mul_comm _ 2, pow_mul,
    ← mul_pow, show (1 / 2 * (2 * d) ^ 2 : ℝ) = 2 * d ^ 2 by ring, mul_pow, ← pow_mul] at h3
  exact_mod_cast h3

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem sum_half (hd : 0 < d) {r : R} {A : Finset (L r)} (hA : #A = d) :
    ∑ _a ∈ A, 1 / (2 * d : ℝ) = 1 / 2 := by
  have d0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [sum_const, hA, nsmul_eq_mul]
  field_simp

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem rational_weight : Rational fun _ : Σ r, L r => 1 / (2 * d : ℝ) := fun _ =>
  div_mem (one_mem _) (mul_mem (ofNat_mem _ 2) (natCast_mem _ d))

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem rational_graph (u : Σ r, L r) : Rational (graphConflict G u) := fun v => by
  unfold graphConflict
  split_ifs
  exacts [one_mem _, zero_mem _]

theorem rooted_graph (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) (o o' : R) (A : ∀ r, Finset (L r))
    (half : ∀ r, r ≠ o → r ≠ o' → #(A r) = d)
    (nested : ∀ r, r ≠ o → r ≠ o' → ∀ a b : L r, (a ∈ A r ↔ b ∈ A r) →
      {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ∨
        {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u}) (a : L o) :
    d ^ (Fintype.card R - 1) ≤ #{x ∈ transversals G | x o = a} := by
  have hd : 0 < d := by
    have := rows o ▸ Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  let _ : LinearOrder R := LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective
  have d0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hw : ∀ _v : Σ r, L r, (0 : ℝ) ≤ 1 / (2 * d) := fun _ => by positivity
  have h1 := sum_weight (L := L) hd rows
  have hN {i} (hi : i ∈ (univ.erase o).erase o') : i ≠ o ∧ i ≠ o' :=
    ⟨ne_of_mem_erase (mem_of_mem_erase hi), ne_of_mem_erase hi⟩
  obtain ⟨t', ht', -, -, hc, hle⟩ := exists_constant (A := A) (N := (univ.erase o).erase o')
    (g := fun x => if x o = a then 1 else 0) hw h1 (fractional_graph hd degree) rational_weight
    rational_graph (fun i hi => sum_half hd (half i (hN hi).1 (hN hi).2))
    (fun i hi => Or.inl fun a b hab => (nested i (hN hi).1 (hN hi).2 a b hab).imp
      graphConflict_le graphConflict_le)
    (fun x => by split_ifs <;> norm_num)
    (fun i hi x b => by rw [Function.update_of_ne (hN hi).1.symm]) _ (Subset.refl _)
  have h2 := pow_le_rooted hw ht' h1 (A := A) (o := o) (o' := o')
    (fun j h h' => sum_half hd (half j h h'))
    (fun j h h' => hc j (mem_erase.mpr ⟨h', mem_erase.mpr ⟨h, mem_univ _⟩⟩)) a
  rw [mean_label ht' h1, mean_graph] at hle
  have h3 := (mul_le_mul_of_nonneg_left h2 (hw ⟨o, a⟩)).trans hle
  have hn : Fintype.card R = Fintype.card R - 1 + 1 :=
    (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨o⟩)).symm
  have e : 1 / (2 * d : ℝ) * (1 / 2) ^ (Fintype.card R - 1) =
      d ^ (Fintype.card R - 1) / (2 * d) ^ Fintype.card R := by
    generalize Fintype.card R - 1 = k at hn ⊢
    rw [hn, pow_succ, mul_pow, one_div_pow]
    field_simp
  rw [e, div_le_div_iff_of_pos_right (by positivity)] at h3
  exact_mod_cast h3

end Graphs

variable {R : Type} [Fintype R] [Nonempty R] {L : R → Type} [∀ r, Fintype (L r)]
variable {G : SimpleGraph (Σ r, L r)} {d : ℕ}

theorem simple_graph (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) (K : Finset R) (few : #K ≤ 7)
    (simple : ∀ r ∉ K,
      (∃ A : Finset (L r), #A = d ∧ ∀ a b : L r, (a ∈ A ↔ b ∈ A) →
        {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ∨
          {u | u.1 ≠ r ∧ G.Adj ⟨r, b⟩ u} ⊆ {u | u.1 ≠ r ∧ G.Adj ⟨r, a⟩ u}) ∨
      (∃ s, ∀ (a : L r) u, u.1 ≠ r → G.Adj ⟨r, a⟩ u → u.1 = s) ∨
      ∃ s s', s ≠ s' ∧ (∀ (a : L r) u, u.1 ≠ r → G.Adj ⟨r, a⟩ u → u.1 = s ∨ u.1 = s') ∧
        #{p : L r × L s | G.Adj ⟨r, p.1⟩ ⟨s, p.2⟩} ≤ d ^ 2 ∧
        #{p : L r × L s' | G.Adj ⟨r, p.1⟩ ⟨s', p.2⟩} ≤ d ^ 2) :
    2 * d ^ Fintype.card R ≤ #(transversals G) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  let _ : LinearOrder R := LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective
  have d0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hw : ∀ _v : Σ r, L r, (0 : ℝ) ≤ 1 / (2 * d) := fun _ => by positivity
  obtain ⟨K', hKK, hK'⟩ : ∃ K', K ⊆ K' ∧ #K' = min 7 (Fintype.card R) :=
    exists_superset_card_eq (le_min few (card_le_univ K)) (min_le_right _ _)
  have hb : RowBound #K' := rowBound_of_le_seven
    (hK' ▸ le_min (by norm_num) Fintype.card_pos) (hK' ▸ min_le_left _ _)
  have mass (r s : R) (h : #{p : L r × L s | G.Adj ⟨r, p.1⟩ ⟨s, p.2⟩} ≤ d ^ 2) :
      ∑ a : L r, 1 / (2 * d : ℝ) *
        load (fun _ => 1 / (2 * d : ℝ)) (graphConflict G) ⟨r, a⟩ s ≤ 1 / 4 := by
    have h2 : ∑ a : L r, ∑ b : L s, graphConflict G ⟨r, a⟩ ⟨s, b⟩ ≤ (d : ℝ) ^ 2 := by
      refine le_trans ?_ (by exact_mod_cast h :
        (#{p : L r × L s | G.Adj ⟨r, p.1⟩ ⟨s, p.2⟩} : ℝ) ≤ (d : ℝ) ^ 2)
      rw [← Fintype.sum_prod_type', ← sum_boole]
      refine sum_le_sum fun p _ => ?_
      unfold graphConflict
      by_cases hp : G.Adj ⟨r, p.1⟩ ⟨s, p.2⟩
      · simp only [hp, and_true, ite_true]
        split_ifs <;> norm_num
      · simp [hp]
    simp only [load, ← mul_sum]
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    field_simp
    norm_num
  have ex (r : R) : ∃ A : Finset (L r), r ∉ K' → #A = d ∧
      (Nested (graphConflict G) r A ∨ (∃ j, ∀ a v, v.1 ≠ j → graphConflict G ⟨r, a⟩ v = 0) ∨
        ∃ j k, j ≠ k ∧ (∀ a v, v.1 ≠ j → v.1 ≠ k → graphConflict G ⟨r, a⟩ v = 0) ∧
          ∑ a, 1 / (2 * d : ℝ) *
            load (fun _ => 1 / (2 * d : ℝ)) (graphConflict G) ⟨r, a⟩ j ≤ 1 / 4 ∧
          ∑ a, 1 / (2 * d : ℝ) *
            load (fun _ => 1 / (2 * d : ℝ)) (graphConflict G) ⟨r, a⟩ k ≤ 1 / 4) := by
    by_cases hr : r ∈ K'
    · exact ⟨∅, fun h => absurd hr h⟩
    obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Finset (L r))) (n := d)
      (by rw [card_univ, rows]; omega)
    rcases simple r fun h => hr (hKK h) with ⟨A, hA, h⟩ | ⟨s, h⟩ | ⟨s, s', hs, h, h2, h3⟩
    · exact ⟨A, fun _ => ⟨hA, Or.inl fun a b hab => (h a b hab).imp graphConflict_le
        graphConflict_le⟩⟩
    · exact ⟨B, fun _ => ⟨hB, Or.inr (Or.inl ⟨s, fun a v hv => ite_eq_right fun h' =>
        hv (h a v h'.1 h'.2)⟩)⟩⟩
    · exact ⟨B, fun _ => ⟨hB, Or.inr (Or.inr ⟨s, s', hs, fun a v hv hv' => ite_eq_right fun h' =>
        (h a v h'.1 h'.2).elim hv hv', mass r s h2, mass r s' h3⟩)⟩⟩
  choose A hA using ex
  have h := bound_of_simple (A := A) hw (sum_weight hd rows) (fractional_graph hd degree)
    rational_weight rational_graph hb (fun i hi => sum_half hd (hA i hi).1) fun i hi => (hA i hi).2
  rw [mean_free_graph, mul_pow, ← div_div, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (by positivity)] at h
  exact_mod_cast h

/-- At least `d / 2` labels without conflicts in every row. -/
theorem two_mul_le_of_free_labels (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    (clear : ∀ r, d ≤ 2 * #{a : L r | ∀ u, u.1 ≠ r → ¬G.Adj ⟨r, a⟩ u}) :
    2 * d ^ Fintype.card R ≤ #(transversals G) := by
  by_cases hn : Fintype.card R ≤ 7
  · exact simple_graph rows degree univ (by rwa [card_univ]) fun r hr => absurd (mem_univ r) hr
  · have h := free_labels_graph rows degree clear
    have h2 : 2 * 5 ^ Fintype.card R ≤ 6 ^ Fintype.card R := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 4 ≤ Fintype.card R by omega)
      rw [hk, pow_add, pow_add]
      have := Nat.pow_le_pow_left (show 5 ≤ 6 by norm_num) k
      omega
    refine Nat.le_of_mul_le_mul_left (h.trans' ?_) (by positivity : 0 < 5 ^ Fintype.card R)
    rw [mul_pow]
    calc _ = 2 * 5 ^ Fintype.card R * d ^ Fintype.card R := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h2

end UnusedClasses

module

public import FactorTwo.Forest
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Masses and graphs

The results for systems with label masses `m`, of sum `2` in every row, and then for graphs with
`2 * d` labels in every row, where every label has mass `1 / d`.
-/

@[expose] public section

namespace FactorTwo

open Finset Function
open scoped Classical

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ i, Fintype (L i)]

/-! ### Masses -/

section Masses

variable [LinearOrder R] {m : ∀ i, L i → ℝ} {c : ∀ i j, L i → L j → ℝ}

/-- Masses of sum `2` in every row and symmetric strengths in `[0, 1]`. -/
structure IsMassSystem (m : ∀ i, L i → ℝ) (c : ∀ i j, L i → L j → ℝ) : Prop where
  nonneg : ∀ i a, 0 ≤ m i a
  sum_two : ∀ i, ∑ a, m i a = 2
  symm : ∀ i j a b, c i j a b = c j i b a
  zero_le : ∀ i j a b, 0 ≤ c i j a b
  le_one : ∀ i j a b, c i j a b ≤ 1

/-- The weighted number of choices. -/
noncomputable def total (m : ∀ i, L i → ℝ) (c : ∀ i j, L i → L j → ℝ) : ℝ :=
  ∑ x : ∀ i, L i, (∏ i, m i (x i)) * ∏ i, ∏ j, if i < j then 1 - c i j (x i) (x j) else 1

/-- The weighted number of choices in the other rows, if row `r` has the label `a`. -/
noncomputable def totalThrough (m : ∀ i, L i → ℝ) (c : ∀ i j, L i → L j → ℝ) (r : R) (a : L r) :
    ℝ :=
  ∑ x : ∀ i, L i with x r = a, (∏ i ∈ univ.erase r, m i (x i)) *
    ∏ i, ∏ j, if i < j then 1 - c i j (x i) (x j) else 1

omit [Fintype R] [LinearOrder R] in
theorem IsMassSystem.isSystem (h : IsMassSystem m c) : IsSystem (fun i a ↦ m i a / 2) c where
  nonneg i a := div_nonneg (h.nonneg i a) two_pos.le
  sum_one i := by rw [← sum_div, h.sum_two, div_self two_ne_zero]
  symm := h.symm
  zero_le := h.zero_le
  le_one := h.le_one

omit [Fintype R] [LinearOrder R] in
theorem load_half (i : R) (a : L i) (j : R) :
    load (fun i a ↦ m i a / 2) c i a j = (∑ b, m j b * c i j a b) / 2 := by
  rw [load, sum_div]
  exact sum_congr rfl fun b _ ↦ by ring

theorem total_eq (m : ∀ i, L i → ℝ) (c : ∀ i j, L i → L j → ℝ) :
    total m c = 2 ^ Fintype.card R * mean (fun i a ↦ m i a / 2) (avoid c univ) := by
  rw [total, mean, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [prod_div_distrib, prod_const, card_univ, avoid]
  field_simp

theorem totalThrough_eq (h : IsMassSystem m c) (r : R) (a : L r) :
    totalThrough m c r a = 2 ^ (Fintype.card R - 1) *
      mean (fun i a ↦ m i a / 2) (through c r (univ.erase r) a) := by
  have h1 : through c r (univ.erase r) a = fun x ↦ avoid c univ (update x r a) :=
    funext fun x ↦ (avoid_update h.symm r a x).symm
  rw [h1, mean_update h.isSystem.sum_one r a, totalThrough, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [prod_div_distrib, prod_const, card_erase_of_mem (mem_univ r), card_univ, avoid]
  field_simp

theorem hub_masses {ι : Type*} (h : IsMassSystem m c) (r : R) (group : R → ι)
    (small : ∀ k, #{i | i ≠ r ∧ group i = k} ≤ 2)
    (apart : ∀ i j, i ≠ r → j ≠ r → group i ≠ group j → ∀ a b, c i j a b = 0)
    (load_le : ∀ i ≠ r, ∀ a, ∑ j with j ≠ i, ∑ b, m j b * c i j a b ≤ 1)
    (load_hub : ∀ k a, ∑ j with j ≠ r ∧ group j = k, ∑ b, m j b * c r j a b ≤ 1) :
    (∀ a, 0 < totalThrough m c r a) ∧
      0 ≤ ∑ a, m r a / 2 * Real.log (totalThrough m c r a) ∧ 2 ≤ total m c := by
  have h1 : Good (fun i a ↦ m i a / 2) c r (univ.erase r) := by
    refine good_hub h.isSystem r group (fun k ↦ ?_) apart (fun i hi a ↦ ?_) fun k a ↦ ?_
    · convert small k
    · simp only [load_half, ← sum_div]
      have := load_le i hi a
      have e : ∑ j with j ≠ i, ∑ b, m j b * c i j a b ≤ 1 := by convert this
      linarith
    · simp only [load_half, ← sum_div]
      have := load_hub k a
      have e : ∑ j with j ≠ r ∧ group j = k, ∑ b, m j b * c r j a b ≤ 1 := by convert this
      linarith
  have h2 (a) := totalThrough_eq h r a
  refine ⟨fun a ↦ h2 a ▸ mul_pos (by positivity) (h1.1 a), ?_, ?_⟩
  · have h3 (a) : Real.log (totalThrough m c r a) = #(univ.erase r) * Real.log 2 +
        Real.log (mean (fun i a ↦ m i a / 2) (through c r (univ.erase r) a)) := by
      rw [h2, Real.log_mul (by positivity) (h1.1 a).ne', Real.log_pow,
        card_erase_of_mem (mem_univ r), card_univ]
    simp only [h3, mul_add, sum_add_distrib, ← sum_mul, h.isSystem.sum_one r, one_mul]
    linarith [h1.2]
  · rw [total_eq]
    calc (2 : ℝ) = 2 ^ Fintype.card R * (2 * (1 / 2) ^ Fintype.card R) := by
          rw [mul_left_comm, ← mul_pow]
          norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (h1.mean_avoid h.isSystem) (by positivity)

theorem three_rows_masses (h : IsMassSystem m c) (rows : Fintype.card R ≤ 3)
    (load_le : ∀ i a, ∑ j with j ≠ i, ∑ b, m j b * c i j a b ≤ 1) (r : R) :
    (∀ a, 0 < totalThrough m c r a) ∧ 0 ≤ ∑ a, m r a / 2 * Real.log (totalThrough m c r a) := by
  have h1 := hub_masses h r (fun _ ↦ ()) (fun _ ↦ ?_) (fun _ _ _ _ h ↦ absurd rfl h)
    (fun i _ ↦ load_le i) fun _ a ↦ by simpa using load_le r a
  · exact ⟨h1.1, h1.2.1⟩
  · simp only [and_true, filter_ne', card_erase_of_mem (mem_univ r), card_univ]
    lia

theorem forest_masses [Nonempty R] (h : IsMassSystem m c) {H : SimpleGraph R} (hH : H.IsAcyclic)
    (link : ∀ i j, ¬ H.Adj i j → ∀ a b, c i j a b = 0)
    (load_le : ∀ i j a, ∑ b, m j b * c i j a b ≤ 1) {w : ∀ i, L i → ℝ} (hw : ∀ i a, 0 < w i a) :
    0 < total (fun i a ↦ m i a * w i a) c ∧
      Real.log 2 + ∑ i, ∑ a, m i a / 2 * Real.log (w i a) ≤
        Real.log (total (fun i a ↦ m i a * w i a) c) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := R)).ne'
  have h1 := log_forest h.isSystem hH link
    (fun i j a ↦ by rw [load_half]; linarith [load_le i j a]) n univ (by rw [card_univ, hn]) w hw
  have h2 : total (fun i a ↦ m i a * w i a) c = 2 ^ (n + 1) *
      mean (fun i a ↦ m i a / 2) fun x ↦ (∏ i, w i (x i)) * avoid c univ x := by
    rw [total, mean, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [prod_div_distrib, prod_const, card_univ, hn, avoid, prod_mul_distrib]
    field_simp
  rw [h2, Real.log_mul (by positivity) h1.1.ne', Real.log_pow]
  refine ⟨mul_pos (by positivity) h1.1, ?_⟩
  push_cast
  linarith [h1.2]

end Masses

/-! ### Graphs -/

/-- The independent transversals: one label in every row, without conflicts. -/
noncomputable def transversals (G : SimpleGraph (Σ i, L i)) : Finset (∀ i, L i) :=
  {x | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}

variable {G : SimpleGraph (Σ i, L i)} {d : ℕ}

/-- The strength of the conflicts of a graph. -/
noncomputable def strength (G : SimpleGraph (Σ i, L i)) (i j : R) (a : L i) (b : L j) : ℝ :=
  if i ≠ j ∧ G.Adj ⟨i, a⟩ ⟨j, b⟩ then 1 else 0

omit [Fintype R] in
theorem isMassSystem (hd : 0 < d) (rows : ∀ i, Fintype.card (L i) = 2 * d) :
    IsMassSystem (fun (i : R) (_ : L i) ↦ 1 / (d : ℝ)) (strength G) where
  nonneg _ _ := by positivity
  sum_two i := by
    rw [sum_const, card_univ, rows, nsmul_eq_mul]
    push_cast
    field_simp
  symm i j a b := by simp only [strength, ne_comm, G.adj_comm]
  zero_le i j a b := by unfold strength; split_ifs <;> norm_num
  le_one i j a b := by unfold strength; split_ifs <;> norm_num

omit [Fintype R] in
theorem sum_strength (i j : R) (a : L i) : ∑ b, 1 / (d : ℝ) * strength G i j a b =
    #{b : L j | i ≠ j ∧ G.Adj ⟨i, a⟩ ⟨j, b⟩} / d := by
  rw [← mul_sum, card_filter]
  push_cast
  simp only [strength]
  ring

/-- The loads from several rows. -/
theorem sum_load (i : R) (a : L i) (B : Finset R) :
    ∑ j ∈ B, ∑ b, 1 / (d : ℝ) * strength G i j a b =
      #{u : Σ i, L i | u.1 ∈ B ∧ u.1 ≠ i ∧ G.Adj ⟨i, a⟩ u} / d := by
  simp only [sum_strength, ← sum_div]
  congr 1
  rw [card_filter, Fintype.sum_sigma]
  push_cast
  rw [← sum_subset (subset_univ B) fun j _ hj ↦ by simp [hj]]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [card_filter]
  push_cast
  exact sum_congr rfl fun b _ ↦ by simp only [hj, true_and, ne_comm]

section

variable [LinearOrder R]

theorem prod_strength (x : ∀ i, L i) :
    (∏ i, ∏ j, if i < j then 1 - strength G i j (x i) (x j) else 1) =
      if x ∈ transversals G then 1 else 0 := by
  simp only [transversals, mem_filter, mem_univ, true_and]
  split_ifs with h
  · refine prod_eq_one fun i _ ↦ prod_eq_one fun j _ ↦ ?_
    split_ifs with hij
    · simp [strength, h i j hij.ne]
    · rfl
  · push Not at h
    obtain ⟨i, j, hij, hadj⟩ := h
    rcases lt_or_gt_of_ne hij with h1 | h1
    · refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
      simp [h1, strength, hij, hadj]
    · refine prod_eq_zero (mem_univ j) (prod_eq_zero (mem_univ i) ?_)
      simp [h1, strength, hij.symm, hadj.symm]

theorem total_graph : total (fun (i : R) (_ : L i) ↦ 1 / (d : ℝ)) (strength G) =
    #(transversals G) / d ^ Fintype.card R := by
  simp only [total, prod_strength, prod_const, card_univ, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, nsmul_eq_mul]
  simp [div_eq_mul_inv]

theorem totalThrough_graph (r : R) (a : L r) :
    totalThrough (fun (i : R) (_ : L i) ↦ 1 / (d : ℝ)) (strength G) r a =
      #{x ∈ transversals G | x r = a} / d ^ (Fintype.card R - 1) := by
  simp only [totalThrough, prod_strength, prod_const, card_erase_of_mem (mem_univ r), card_univ,
    mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_const, filter_filter, nsmul_eq_mul]
  rw [show ({x | x r = a ∧ x ∈ transversals G} : Finset (∀ i, L i)) =
    {x ∈ transversals G | x r = a} by ext x; simp [and_comm]]
  simp [div_eq_mul_inv]

end

theorem hub_graph {ι : Type*} (rows : ∀ i, Fintype.card (L i) = 2 * d) (r : R) (group : R → ι)
    (small : ∀ k, #{i | i ≠ r ∧ group i = k} ≤ 2)
    (apart : ∀ u v, G.Adj u v → u.1 ≠ r → v.1 ≠ r → u.1 ≠ v.1 → group u.1 = group v.1)
    (degree : ∀ v, v.1 ≠ r → #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d)
    (degree_hub : ∀ (a : L r) k, #{u | u.1 ≠ r ∧ group u.1 = k ∧ G.Adj ⟨r, a⟩ u} ≤ d) :
    (d ^ (Fintype.card R - 1)) ^ (2 * d) ≤ ∏ a, #{x ∈ transversals G | x r = a} ∧
      2 * d ^ Fintype.card R ≤ #(transversals G) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have _ : IsEmpty (L r) := Fintype.card_eq_zero_iff.mp (by simpa using rows r)
    have _ : Nonempty R := ⟨r⟩
    simp
  let _ : LinearOrder R := LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := hub_masses (isMassSystem (G := G) hd rows) r group (fun k ↦ by convert small k)
    (fun i j hi hj hij a b ↦ ?_) (fun i hi a ↦ ?_) fun k a ↦ ?_
  · simp only [totalThrough_graph, total_graph] at h
    have hD : (0 : ℝ) < d ^ (Fintype.card R - 1) := by positivity
    constructor
    · have h1 (a) : (0 : ℝ) < #{x ∈ transversals G | x r = a} := by
        simpa using (div_pos_iff_of_pos_right hD).mp (h.1 a)
      have h2 := h.2.1
      simp only [Real.log_div (h1 _).ne' hD.ne', ← mul_sum, sum_sub_distrib, sum_const, card_univ,
        rows, nsmul_eq_mul] at h2
      have h3 := nonneg_of_mul_nonneg_right h2 (by positivity)
      rw [← Real.log_prod fun a _ ↦ (h1 a).ne', ← Real.log_pow, sub_nonneg,
        Real.log_le_log_iff (by positivity) (prod_pos fun a _ ↦ h1 a)] at h3
      exact_mod_cast h3
    · have h1 := h.2.2
      rw [le_div_iff₀ (by positivity)] at h1
      exact_mod_cast h1
  · rw [strength, ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hij (apart _ _ h2 hi hj h1)
  · rw [sum_load, div_le_one hd0, Nat.cast_le]
    refine (card_le_card fun u hu ↦ ?_).trans (degree ⟨i, a⟩ hi)
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact hu.2
  · rw [sum_load, div_le_one hd0, Nat.cast_le]
    refine (card_le_card fun u hu ↦ ?_).trans (degree_hub a k)
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact ⟨hu.1.1, hu.1.2, hu.2.2⟩

theorem three_rows_graph (rows : ∀ i, Fintype.card (L i) = 2 * d) (three : Fintype.card R ≤ 3)
    (degree : ∀ v, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) (r : R) :
    (d ^ (Fintype.card R - 1)) ^ (2 * d) ≤ ∏ a, #{x ∈ transversals G | x r = a} := by
  refine (hub_graph rows r (fun _ ↦ ()) (fun _ ↦ ?_) (fun _ _ _ _ _ _ ↦ rfl) (fun v _ ↦ degree v)
    fun a _ ↦ by simpa using degree ⟨r, a⟩).1
  simp only [and_true, filter_ne', card_erase_of_mem (mem_univ r), card_univ]
  lia

theorem forest_graph [Nonempty R] (rows : ∀ i, Fintype.card (L i) = 2 * d) {H : SimpleGraph R}
    (hH : H.IsAcyclic) (link : ∀ u v, G.Adj u v → u.1 ≠ v.1 → H.Adj u.1 v.1)
    (degree : ∀ v j, j ≠ v.1 → #{b : L j | G.Adj v ⟨j, b⟩} ≤ d) :
    2 * d ^ Fintype.card R ≤ #(transversals G) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  let _ : LinearOrder R := LinearOrder.lift' (Fintype.equivFin R) (Fintype.equivFin R).injective
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := forest_masses (isMassSystem (G := G) hd rows) hH (fun i j hij a b ↦ ?_)
    (fun i j a ↦ ?_) (w := fun _ _ ↦ 1) fun _ _ ↦ one_pos
  · simp only [mul_one, Real.log_one, mul_zero, sum_const_zero, add_zero, total_graph] at h
    have h1 := (Real.log_le_log_iff two_pos h.1).mp h.2
    rw [le_div_iff₀ (by positivity)] at h1
    exact_mod_cast h1
  · rw [strength, ite_eq_right]
    exact fun h ↦ hij (link _ _ h.2 h.1)
  · rw [sum_strength, div_le_one hd0, Nat.cast_le]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simpa [hij] using degree ⟨i, a⟩ j hij.symm

end FactorTwo

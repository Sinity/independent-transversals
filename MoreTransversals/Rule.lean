module

public import MoreTransversals.RootPair
public import MoreTransversals.RootTriple
public import MoreTransversals.Assembly

@[expose] public section

/-!
# The rule with three helpers

For a word `T` let `N(D)` be the number of members of the family that agree with `T` on `D`. The
steps give `(5 |D| - n) d N(D) ≤ (37 / 3) ∑ i ∈ D, N(D \ i)`. Summed with powers of `s` this is a
linear inequality for the potential of `T` and of `T` without one row.
-/

namespace MoreTransversals

open Finset Function
open ConstantTen (deg sum_deg Closed bl mem_bl bl_eq_empty)
open Potential (pot agr ind)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable section

variable {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {D : Finset ι} {X : ι → κ}
  {F : Finset (ι → κ)} {i j l m : ι} {a : κ} {u : ι × κ}

section

variable (h : Closed G d F)
include h

/-- **All steps that write one label.** -/
theorem three_forward (hX : X ∈ F) (hi : i ∈ D) (a : κ) :
    4 - bad G X (i, a) - 3 * hit G D X (i, a) - charge G X (L3 G d D X) (i, a) ≤
      ∑ Y ∈ arrive F D X i a, three G d i X Y := by
  simp only [three_eq, sum_add_distrib]
  have p0 : 0 ≤ ∑ Y ∈ arrive F D X i a, part0 i X Y := sum_nonneg fun _ _ ↦ part0_nonneg
  have p1 : 0 ≤ ∑ Y ∈ arrive F D X i a, part1 G d i X Y := sum_nonneg fun _ _ ↦ part1_nonneg h
  have p2 : 0 ≤ ∑ Y ∈ arrive F D X i a, part2 G d i X Y := sum_nonneg fun _ _ ↦ part2_nonneg h
  have p3 : 0 ≤ ∑ Y ∈ arrive F D X i a, part3 G d i X Y := sum_nonneg fun _ _ ↦ part3_nonneg h
  have p4 : 0 ≤ ∑ Y ∈ arrive F D X i a, part4 G d i X Y := sum_nonneg fun _ _ ↦ part4_nonneg
  have g1 := bad_nonneg (G := G) (X := X) (i, a)
  have g2 := hit_nonneg (G := G) (D := D) (X := X) (i, a)
  have g3 := charge_nonneg (G := G) (X := X) (L3_nonneg (G := G) (d := d) (D := D) (X := X)) (i, a)
  by_cases hu : bl G X (i, a) = ∅
  · have h1 : 4 ≤ ∑ Y ∈ arrive F D X i a, part0 i X Y := by
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun Y ↦ part0 i X Y)
        (fun _ _ ↦ part0_nonneg) (mem_filter.2 ⟨put h hX (bl_eq_empty.1 hu),
          update_self .., (Kept.refl i).root a⟩))
      rw [part0, ite_eq_left]
      exact fun k hk ↦ update_of_ne (by simpa using hk) _ _
    linarith
  have hb1 := one_le_bad hu
  by_cases hD : Disjoint (bl G X (i, a)) D
  swap
  · rw [hit_eq_one hD]
    linarith
  have hcard := card_pos.2 (ne_empty_iff_nonempty.1 hu)
  rcases (by omega : #(bl G X (i, a)) = 1 ∨ #(bl G X (i, a)) = 2 ∨ #(bl G X (i, a)) = 3 ∨
    4 ≤ #(bl G X (i, a))) with hc | hc | hc | hc
  · obtain ⟨j, hj⟩ := card_eq_one.1 hc
    have hjD : j ∉ D := fun e ↦ disjoint_left.1 hD (by simp [hj]) e
    have := root_one h hX hi hjD hj
    have : bad G X (i, a) = 1 := by simp [bad, hc]
    have : charge G X (L3 G d D X) (i, a) = L3 G d D X j := by simp [charge, hj]
    linarith
  · obtain ⟨j, l, hjl, hj⟩ := card_eq_two.1 hc
    have hjD : j ∉ D := fun e ↦ disjoint_left.1 hD (by simp [hj]) e
    have hlD : l ∉ D := fun e ↦ disjoint_left.1 hD (by simp [hj]) e
    have := root_two h hX hi hjD hlD hjl hj
    have : bad G X (i, a) = 2 := by simp [bad, hc]
    have : charge G X (L3 G d D X) (i, a) = L3 G d D X j + L3 G d D X l := by
      rw [charge, hj, sum_pair hjl]
    linarith
  · obtain ⟨j, l, m, hjl, hjm, hlm, hj⟩ := card_eq_three.1 hc
    have hjD : j ∉ D := fun e ↦ disjoint_left.1 hD (by simp [hj]) e
    have hlD : l ∉ D := fun e ↦ disjoint_left.1 hD (by simp [hj]) e
    have hmD : m ∉ D := fun e ↦ disjoint_left.1 hD (by simp [hj]) e
    have := root_three h hX hi hjD hlD hmD hjl hjm hlm hj
    have : bad G X (i, a) = 3 := by simp [bad, hc]
    have : charge G X (L3 G d D X) (i, a) = L3 G d D X j + (L3 G d D X l + L3 G d D X m) := by
      rw [charge, hj, sum_insert (by simp [hjl, hjm]), sum_pair hlm]
    linarith
  · have : (4 : ℝ) ≤ bad G X (i, a) := by unfold bad; exact_mod_cast hc
    linarith

omit [DecidableEq κ] in
/-- Each row blocks labels of mass at most one. -/
theorem sum_blocked (j : ι) : ∑ i, ∑ a, (if j ∈ bl G X (i, a) then (1 : ℝ) else 0) / d ≤ 1 := by
  have hd := h.d_pos
  have h1 := h.blocked_le X j
  rw [← Fintype.sum_prod_type (f := fun v ↦ (if j ∈ bl G X v then (1 : ℝ) else 0) / d), ← sum_div,
    div_le_one hd, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h1

omit [DecidableEq κ] in
theorem sum_bad : ∑ i, ∑ a, bad G X (i, a) / d ≤ Fintype.card ι := by
  have e (v : ι × κ) : bad G X v = ∑ j, if j ∈ bl G X v then (1 : ℝ) else 0 := by
    simp [bad, bl]
  simp only [e, sum_div]
  calc
    _ = ∑ j, ∑ i, ∑ a, (if j ∈ bl G X (i, a) then (1 : ℝ) else 0) / d := by
      rw [sum_comm (s := (univ : Finset ι)) (t := (univ : Finset ι))]
      exact sum_congr rfl fun i _ ↦ sum_comm
    _ ≤ ∑ _j : ι, (1 : ℝ) := sum_le_sum fun j _ ↦ sum_blocked h j
    _ = _ := by simp

omit [DecidableEq κ] in
theorem sum_hit : ∑ i, ∑ a, hit G D X (i, a) / d ≤ #D := by
  have hd := h.d_pos
  have e (v : ι × κ) : hit G D X v ≤ ∑ j ∈ D, if j ∈ bl G X v then (1 : ℝ) else 0 := by
    unfold hit
    split_ifs with hD
    · exact sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    · obtain ⟨j, hj, hjD⟩ := not_disjoint_iff.1 hD
      refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ ↦ by split_ifs <;> norm_num) hjD)
      rw [ite_eq_left hj]
  calc
    _ ≤ ∑ i, ∑ a, (∑ j ∈ D, if j ∈ bl G X (i, a) then (1 : ℝ) else 0) / d :=
      sum_le_sum fun i _ ↦ sum_le_sum fun a _ ↦ div_le_div_of_nonneg_right (e _) hd.le
    _ = ∑ j ∈ D, ∑ i, ∑ a, (if j ∈ bl G X (i, a) then (1 : ℝ) else 0) / d := by
      simp only [sum_div]
      rw [sum_comm (s := D)]
      exact sum_congr rfl fun i _ ↦ sum_comm
    _ ≤ ∑ _j ∈ D, (1 : ℝ) := sum_le_sum fun j _ ↦ sum_blocked h j
    _ = _ := by simp

omit [DecidableEq κ] in
theorem sum_charge {f : ι → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∑ i, ∑ a, charge G X f (i, a) / d ≤ ∑ j, f j := by
  simp only [charge, sum_blockers]
  rw [sum_comm]
  refine sum_le_sum fun l _ ↦ ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (hf l) (sum_nb_le h _)

omit [DecidableEq κ] in
/-- The costs of the rows of `D`. -/
theorem sum_costs : ∑ i ∈ D, ∑ a, (bad G X (i, a) + 3 * hit G D X (i, a) +
    charge G X (L3 G d D X) (i, a)) / d ≤ Fintype.card ι + 3 * #D := by
  have hd := h.d_pos
  have h1 := sum_bad (X := X) h
  have h2 := sum_hit (X := X) (D := D) h
  have h3 := sum_charge (X := X) h (L3_nonneg (G := G) (d := d) (D := D) (X := X))
  have h4 : ∑ j, L3 G d D X j = ∑ j ∈ Dᶜ, ∑ c, (bad G X (j, c) + 2 * hit G D X (j, c) +
      charge G X (L2 G d D X) (j, c)) / d := by
    rw [← sum_add_sum_compl D, sum_eq_zero (s := D) fun j hj ↦ by simp [L3, row, hj], zero_add]
    refine sum_congr rfl fun j hj ↦ ?_
    simp [L3, row, mem_compl.1 hj]
  rw [h4] at h3
  rw [← sum_add_sum_compl D] at h1 h2 h3
  have h5 : ∑ j ∈ Dᶜ, ∑ c, charge G X (L2 G d D X) (j, c) / d ≤
      ∑ j ∈ Dᶜ, ∑ c, charge G X (L3 G d D X) (j, c) / d :=
    sum_le_sum fun j _ ↦ sum_le_sum fun c _ ↦
      div_le_div_of_nonneg_right (charge_mono L2_le_L3 _) hd.le
  have h6 : 0 ≤ ∑ j ∈ Dᶜ, ∑ c, hit G D X (j, c) / d :=
    sum_nonneg fun j _ ↦ sum_nonneg fun c _ ↦ div_nonneg (hit_nonneg _) hd.le
  simp only [add_div, sum_add_distrib, mul_div_assoc, ← mul_sum] at h3 ⊢
  linarith

omit [DecidableEq κ] in
/-- The lower bounds for the steps that write one label, over all labels of the rows of `D`. -/
theorem sum_gain : (5 * #D - Fintype.card ι : ℝ) * d ≤
    ∑ i ∈ D, ∑ a, (4 - bad G X (i, a) - 3 * hit G D X (i, a) -
      charge G X (L3 G d D X) (i, a)) := by
  have hd := h.d_pos
  have h2 := sum_costs (X := X) (D := D) h
  have h3 : ∑ i ∈ D, ∑ a, (4 - bad G X (i, a) - 3 * hit G D X (i, a) -
      charge G X (L3 G d D X) (i, a)) = (8 * #D - ∑ i ∈ D, ∑ a, (bad G X (i, a) +
        3 * hit G D X (i, a) + charge G X (L3 G d D X) (i, a)) / d) * d := by
    rw [sub_mul, sum_mul]
    simp only [sum_mul, div_mul_cancel₀ _ hd.ne']
    have : (8 * #D * d : ℝ) = ∑ _i ∈ D, ∑ _a : κ, (4 : ℝ) := by
      rw [sum_const, sum_const, card_univ, h.size, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    rw [this, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ by ring
  rw [h3]
  exact mul_le_mul_of_nonneg_right (by linarith) hd.le

/-- **The steps from one member.** -/
theorem forward_total (hX : X ∈ F) : (5 * #D - Fintype.card ι : ℝ) * d ≤
    ∑ i ∈ D, ∑ Y ∈ F with Kept D X i Y, three G d i X Y := by
  refine (sum_gain (X := X) h).trans (sum_le_sum fun i hi ↦ ?_)
  rw [← sum_fiberwise (F.filter (Kept D X i)) fun Y ↦ Y i]
  refine sum_le_sum fun a _ ↦ (three_forward h hX hi a).trans (le_of_eq ?_)
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext Y
  simp only [arrive, mem_filter]
  tauto

/-- The steps from one member that change the label of the root. -/
theorem forward_new (hX : X ∈ F) : (5 * #D - Fintype.card ι : ℝ) * d - 4 * #D ≤
    ∑ i ∈ D, ∑ Y ∈ F with Kept D X i Y ∧ Y i ≠ X i, three G d i X Y := by
  have h1 := sum_gain (X := X) (D := D) h
  have h2 : (4 * #D : ℝ) = ∑ _i ∈ D, (4 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [h2]
  refine (sub_le_sub_right h1 _).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← sum_fiberwise (F.filter fun Y ↦ Kept D X i Y ∧ Y i ≠ X i) fun Y ↦ Y i,
    ← add_sum_erase _ _ (mem_univ (X i)), ← add_sum_erase _ _ (mem_univ (X i))]
  have g1 := bad_nonneg (G := G) (X := X) (i, X i)
  have g2 := hit_nonneg (G := G) (D := D) (X := X) (i, X i)
  have g3 := charge_nonneg (G := G) (X := X) (L3_nonneg (G := G) (d := d) (D := D) (X := X))
    (i, X i)
  have h3 : 0 ≤ ∑ Y ∈ F.filter (fun Y ↦ Kept D X i Y ∧ Y i ≠ X i) with Y i = X i,
      three G d i X Y := sum_nonneg fun _ _ ↦ three_nonneg h
  have h4 : ∑ a ∈ univ.erase (X i), (4 - bad G X (i, a) - 3 * hit G D X (i, a) -
      charge G X (L3 G d D X) (i, a)) ≤ ∑ a ∈ univ.erase (X i),
        ∑ Y ∈ F.filter (fun Y ↦ Kept D X i Y ∧ Y i ≠ X i) with Y i = a, three G d i X Y := by
    refine sum_le_sum fun a ha ↦ (three_forward h hX hi a).trans (le_of_eq ?_)
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext Y
    have := ne_of_mem_erase ha
    simp only [arrive, mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3, h2 ▸ this⟩, h2⟩
    · rintro ⟨⟨h1, h3, -⟩, h2⟩
      exact ⟨h1, h2, h3⟩
  linarith

end

/-- The number of members of `F` that agree with `T` on `D`. -/
def agree (F : Finset (ι → κ)) (T : ι → κ) (D : Finset ι) : ℝ := #{X ∈ F | ∀ i ∈ D, T i = X i}

/-- **The rule with three helpers**, for the members that agree with a word on `D`. -/
theorem agree_rule (h : Closed G d F) (T : ι → κ) (D : Finset ι) :
    (5 * #D - Fintype.card ι : ℝ) * d * agree F T D ≤ 37 / 3 * ∑ i ∈ D, agree F T (D.erase i) := by
  let A (D : Finset ι) : Finset (ι → κ) := {X ∈ F | ∀ i ∈ D, T i = X i}
  calc
    _ = ∑ X ∈ A D, (5 * #D - Fintype.card ι : ℝ) * d := by
      rw [sum_const, nsmul_eq_mul, agree, mul_comm]
    _ ≤ ∑ X ∈ A D, ∑ i ∈ D, ∑ Y ∈ F with Kept D X i Y, three G d i X Y :=
      sum_le_sum fun X hX ↦ forward_total h (mem_filter.1 hX).1
    _ = ∑ i ∈ D, ∑ X ∈ A D, ∑ Y ∈ F with Kept D X i Y, three G d i X Y := sum_comm
    _ ≤ ∑ i ∈ D, ∑ X : ι → κ, ∑ Y ∈ A (D.erase i),
        (if X i = T i then three G d i X Y else 0) := by
      refine sum_le_sum fun i hi ↦ ?_
      have h0 (X Y) : 0 ≤ if X i = T i then three G d i X Y else 0 := by
        split_ifs
        · exact three_nonneg h
        · rfl
      refine le_trans (sum_le_sum fun X hX ↦ ?_) (sum_le_sum_of_subset_of_nonneg
        (subset_univ (A D)) fun X _ _ ↦ sum_nonneg fun Y _ ↦ h0 X Y)
      have hX' := (mem_filter.1 hX).2
      simp only [(hX' i hi).symm, ite_true]
      refine sum_le_sum_of_subset_of_nonneg (fun Y hY ↦ ?_) fun Y _ _ ↦ three_nonneg h
      obtain ⟨hY, hk⟩ := mem_filter.1 hY
      refine mem_filter.2 ⟨hY, fun k hk' ↦ ?_⟩
      rw [mem_erase] at hk'
      rw [hk k hk'.2 hk'.1, hX' k hk'.2]
    _ = ∑ i ∈ D, ∑ Y ∈ A (D.erase i), ∑ X : ι → κ, (if X i = T i then three G d i X Y else 0) :=
      sum_congr rfl fun i _ ↦ sum_comm
    _ ≤ ∑ i ∈ D, ∑ _Y ∈ A (D.erase i), 37 / 3 :=
      sum_le_sum fun i _ ↦ sum_le_sum fun Y _ ↦ three_back h i (T i) Y
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, mul_sum, agree, A]
      exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The potential as a sum over the sets of agreement. -/
theorem pot_expand (T : ι → κ) (s : ℝ) (S : Finset ι) :
    pot (ind F) s S T = ∑ D ∈ S.powerset, s ^ #D * agree F T D := by
  have e (X : ι → κ) : agr s S T X =
      ∑ D ∈ S.powerset, if ∀ i ∈ D, T i = X i then s ^ #D else 0 := by
    have : agr s S T X = ∏ i ∈ S, (1 + if T i = X i then s else 0) :=
      prod_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [this, prod_one_add]
    refine sum_congr rfl fun D _ ↦ ?_
    split_ifs with hD
    · rw [prod_congr rfl fun i hi ↦ ite_eq_left (hD i hi), prod_const]
    · push Not at hD
      obtain ⟨i, hi, hne⟩ := hD
      exact prod_eq_zero hi (ite_eq_right hne)
  simp only [pot, e, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun D _ ↦ ?_
  rw [agree, card_filter, Nat.cast_sum, mul_sum, ← sum_filter_add_sum_filter_not univ (· ∈ F)]
  rw [sum_eq_zero (s := univ.filter (· ∉ F)) fun X hX ↦ by simp [ind, (mem_filter.1 hX).2],
    add_zero, filter_univ_mem]
  refine sum_congr rfl fun X hX ↦ ?_
  simp only [ind, hX, ite_true]
  split_ifs <;> simp

/-- **The rule with three helpers** for potentials. -/
theorem three_rule (h : Closed G d F) (T : ι → κ) {s : ℝ} (hs : 0 ≤ s) :
    4 * Fintype.card ι * d * pot (ind F) s univ T ≤
      (5 * d + 37 / 3 * s) * ∑ i, pot (ind F) s (univ.erase i) T := by
  -- rows outside a set of agreement
  have e1 : ∑ i, pot (ind F) s (univ.erase i) T =
      ∑ D : Finset ι, (Fintype.card ι - #D : ℝ) * (s ^ #D * agree F T D) := by
    simp only [pot_expand]
    have (i : ι) : ∑ D ∈ (univ.erase i).powerset, s ^ #D * agree F T D =
        ∑ D : Finset ι, if i ∉ D then s ^ #D * agree F T D else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext D
      simp [subset_erase]
    rw [sum_congr rfl fun i _ ↦ this i, sum_comm]
    refine sum_congr rfl fun D _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_not, filter_univ_mem, card_univ_sdiff,
      Nat.cast_sub (card_le_univ D)]
  have e2 : ∑ D : Finset ι, ∑ i ∈ D, s ^ #D * agree F T (D.erase i) =
      s * ∑ i, pot (ind F) s (univ.erase i) T := by
    simp only [pot_expand, mul_sum]
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun p _ ↦ ⟨p.2, p.1.erase p.2⟩) (fun p _ ↦ ⟨insert p.1 p.2, p.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨D, i⟩ hD
      simp [subset_erase]
    · rintro ⟨i, D⟩ hD
      simp
    · rintro ⟨D, i⟩ hD
      simp only [mem_sigma, mem_univ, true_and] at hD
      simp [insert_erase hD]
    · rintro ⟨i, D⟩ hD
      simp only [mem_sigma, mem_univ, true_and, mem_powerset, subset_erase] at hD
      simp [erase_insert hD.2]
    · rintro ⟨D, i⟩ hD
      simp only [mem_sigma, mem_univ, true_and] at hD
      rw [← card_erase_add_one hD, pow_succ]
      ring
  have e3 : pot (ind F) s univ T = ∑ D : Finset ι, s ^ #D * agree F T D := by
    rw [pot_expand, powerset_univ]
  have h1 : ∑ D : Finset ι, s ^ #D * ((5 * #D - Fintype.card ι : ℝ) * d * agree F T D) ≤
      ∑ D : Finset ι, s ^ #D * (37 / 3 * ∑ i ∈ D, agree F T (D.erase i)) :=
    sum_le_sum fun D _ ↦ mul_le_mul_of_nonneg_left (agree_rule h T D) (pow_nonneg hs _)
  have h2 : ∑ D : Finset ι, s ^ #D * (37 / 3 * ∑ i ∈ D, agree F T (D.erase i)) =
      37 / 3 * (s * ∑ i, pot (ind F) s (univ.erase i) T) := by
    rw [← e2, mul_sum]
    refine sum_congr rfl fun D _ ↦ ?_
    simp only [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have h3 : ∑ D : Finset ι, s ^ #D * ((5 * #D - Fintype.card ι : ℝ) * d * agree F T D) =
      4 * Fintype.card ι * d * pot (ind F) s univ T -
        5 * d * ∑ i, pot (ind F) s (univ.erase i) T := by
    rw [e1, e3, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun D _ ↦ by ring
  linarith

end

end MoreTransversals

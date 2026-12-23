module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Permanent
import Gurvits.Equality
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Private colours

There are `n` rows. The row `i` chooses the colour `v` with probability `a i v`, and all choices are
independent. A colour is private if exactly one row chooses it.

* `private_set_le`: if `m` colours each have total probability `1`, then all of them are private
  with probability at least `n (n - 1) ⋯ (n - m + 1) (n - m) ^ (n - m) / n ^ n`.
* `private_rows_le`: if `a` is doubly stochastic and `u` is the number of rows whose colour no other
  row has, then the mean of `u.choose m` is at least `n.choose m` times this number.

These are the values for the matrix with all entries `1 / n`, and only for it: equality holds in the
first bound if and only if `a i c = 1 / n` for all `i` and all colours `c` of the set
(`private_set_eq_iff`), and in the second for `1 ≤ m ≤ n` if and only if all entries are `1 / n`
(`private_rows_eq_iff`).

The probability in the first bound is a multiple of the permanent of a doubly stochastic matrix `B`
(`exists_matrix`). Its columns are those of the `m` colours and `n - m` equal columns for all other
colours together. So the bounds follow from van der Waerden's bound for permanents, the theorem of
Egorychev and Falikman, and the cases of equality from its case of equality.
-/

@[expose] public section

open Finset Function

namespace PrivateColours

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]

/-- The value for the matrix with all entries `1 / n`. -/
noncomputable def flat (n m : ℕ) : ℝ := (n.descFactorial m : ℝ) * (n - m : ℕ) ^ (n - m) / n ^ n

lemma pow_self_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · positivity

lemma flat_pos {n m : ℕ} (h : m ≤ n) : 0 < flat n m :=
  div_pos (mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr h) (pow_self_pos _))
    (pow_self_pos _)

lemma factorial_div_pow_pos (n : ℕ) : (0 : ℝ) < n.factorial / (n : ℝ) ^ n :=
  div_pos (by exact_mod_cast n.factorial_pos) (pow_self_pos n)

open scoped Classical in
/-- If the colours of `C` are private, there are `k !` ways to give the other rows the `k`
additional columns. -/
lemma card_equiv {k : ℕ} {C : Finset V} (hk : Fintype.card I = #C + k) (x : I → V) :
    #{τ : C ⊕ Fin k ≃ I | (∀ c : C, x (τ (.inl c)) = c) ∧ ∀ l, x (τ (.inr l)) ∉ C} =
      if ∀ c ∈ C, ∃! i, x i = c then k.factorial else 0 := by
  split_ifs with h
  swap
  · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun τ _ hτ ↦
      h fun c hc ↦ ⟨τ (.inl ⟨c, hc⟩), hτ.1 ⟨c, hc⟩, fun i hi ↦ ?_⟩)
    obtain ⟨j, rfl⟩ := τ.surjective i
    rcases j with d | l
    · rw [show d = ⟨c, hc⟩ from Subtype.ext ((hτ.1 d).symm.trans hi)]
    · exact absurd (hi ▸ hc) (hτ.2 l)
  choose f hf hf' using h
  let e : C ≃ {i // x i ∈ C} :=
    { toFun c := ⟨f c c.2, (hf c c.2).symm ▸ c.2⟩
      invFun i := ⟨x i, i.2⟩
      left_inv c := Subtype.ext (hf c c.2)
      right_inv i := Subtype.ext (hf' _ i.2 i rfl).symm }
  have hS : Fintype.card {i // x i ∉ C} = k := by
    have h1 := Fintype.card_congr e
    rw [Fintype.card_coe] at h1
    rw [Fintype.card_subtype_compl, ← h1, hk, Nat.add_sub_cancel_left]
  calc _ = #(univ : Finset (Fin k ≃ {i // x i ∉ C})) := (card_bij
        (fun σ _ ↦ (e.sumCongr σ).trans (Equiv.sumCompl fun i ↦ x i ∈ C)) ?_ ?_ ?_).symm
    _ = k.factorial := by
        rw [card_univ, Fintype.card_equiv (Fintype.equivFinOfCardEq hS).symm, Fintype.card_fin]
  · exact fun σ _ ↦ mem_filter.mpr ⟨mem_univ _, fun c ↦ hf c c.2, fun l ↦ (σ l).2⟩
  · exact fun σ _ σ' _ h ↦ Equiv.ext fun l ↦
      Subtype.ext (congrArg (fun τ : C ⊕ Fin k ≃ I ↦ τ (.inr l)) h)
  · intro τ hτ
    have hτ := (mem_filter.mp hτ).2
    let g (l : Fin k) : {i // x i ∉ C} := ⟨τ (.inr l), hτ.2 l⟩
    have hg : Injective g := fun l l' h ↦ Sum.inr_injective (τ.injective (congrArg (·.1) h))
    refine ⟨.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg, by rw [hS, Fintype.card_fin]⟩), mem_univ _, Equiv.ext fun j ↦ ?_⟩
    rcases j with c | l
    · exact (hf' c c.2 _ (hτ.1 c)).symm
    · rfl

open scoped Classical in
/-- The matrix `B` with the columns of the colours of `C` and equal columns for all other colours
together. The probability that all colours of `C` are private is a multiple of its permanent. -/
theorem exists_matrix (a : I → V → ℝ) (nonneg : ∀ i v, 0 ≤ a i v)
    (row : ∀ i, ∑ v, a i v = 1) (C : Finset V) (column : ∀ c ∈ C, ∑ i, a i c = 1) :
    #C ≤ Fintype.card I ∧ ∃ B : Matrix I I ℝ, B ∈ doublyStochastic ℝ I ∧
      (∑ x : I → V with ∀ c ∈ C, ∃! i, x i = c, ∏ i, a i (x i)) *
          ((Fintype.card I).factorial / (Fintype.card I : ℝ) ^ Fintype.card I) =
        flat (Fintype.card I) #C * B.permanent ∧
      ((∀ i j, B i j = 1 / Fintype.card I) ↔ ∀ i, ∀ c ∈ C, a i c = 1 / Fintype.card I) := by
  have hC : (#C : ℝ) ≤ Fintype.card I := by
    have h1 : ∑ c ∈ C, ∑ i, a i c = #C := by rw [sum_congr rfl column]; simp
    have h2 : ∑ i : I, ∑ v, a i v = Fintype.card I := by simp [row]
    rw [← h1, ← h2, sum_comm]
    exact sum_le_sum fun i _ ↦ sum_le_univ_sum_of_nonneg (nonneg i)
  have hC : #C ≤ Fintype.card I := by exact_mod_cast hC
  refine ⟨hC, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card I = #C + k := ⟨_, (Nat.add_sub_of_le hC).symm⟩
  let r (i : I) : ℝ := ∑ v with v ∉ C, a i v
  have hr (i : I) : ∑ c ∈ C, a i c + r i = 1 := by
    rw [← row i, ← sum_filter_add_sum_filter_not univ (· ∈ C)]
    simp [r]
  let b (i : I) : C ⊕ Fin k → ℝ := Sum.elim (fun c ↦ a i c) fun _ ↦ r i / k
  let e : C ⊕ Fin k ≃ I := Fintype.equivOfCardEq (by simp [hk])
  let B : Matrix I I ℝ := fun i j ↦ b i (e.symm j)
  have hB : B ∈ doublyStochastic ℝ I := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · change 0 ≤ b i (e.symm j)
      rcases e.symm j with c | l
      · exact nonneg i c
      · exact div_nonneg (sum_nonneg fun v _ ↦ nonneg i v) (Nat.cast_nonneg k)
    · change ∑ j, b i (e.symm j) = 1
      rw [e.symm.sum_comp (b i), Fintype.sum_sum_type]
      simp only [b, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [sum_coe_sort C fun c ↦ a i c]
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · have h1 : ∑ i, r i = 0 := by
          have h2 : ∑ i, (∑ c ∈ C, a i c + r i) = Fintype.card I := by simp [hr]
          rw [sum_add_distrib, sum_comm, sum_congr rfl column, hk] at h2
          simpa using h2
        have h3 := (sum_eq_zero_iff_of_nonneg fun i _ ↦
          sum_nonneg fun v _ ↦ nonneg i v).mp h1 i (mem_univ i)
        have h4 := hr i
        rw [show r i = 0 from h3, add_zero] at h4
        simp [h4]
      · have : (k : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
        rw [mul_div_cancel₀ _ this, hr]
    · change ∑ i, b i (e.symm j) = 1
      rcases e.symm j with c | l
      · exact column c c.2
      · have h0 : (k : ℝ) ≠ 0 := by exact_mod_cast l.pos.ne'
        change ∑ i, r i / k = 1
        have h2 : ∑ i, (∑ c ∈ C, a i c + r i) = Fintype.card I := by simp [hr]
        rw [sum_add_distrib, sum_comm, sum_congr rfl column, hk] at h2
        rw [← sum_div, div_eq_one_iff_eq h0]
        simpa using h2
  have h2 : (k : ℝ) ^ k * B.permanent =
      ∑ τ : C ⊕ Fin k ≃ I, (∏ c : C, a (τ (.inl c)) c) * ∏ l, r (τ (.inr l)) := by
    rw [Matrix.permanent, mul_sum, ← (Equiv.equivCongr e (Equiv.refl I)).sum_comp]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [← e.prod_comp, Fintype.prod_sum_type]
    simp only [B, b, Equiv.equivCongr_apply_apply, Equiv.symm_apply_apply, Equiv.refl_apply,
      Sum.elim_inl, Sum.elim_inr, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · simp
    · have : (k : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      field_simp
  have h3 (τ : C ⊕ Fin k ≃ I) : (∏ c : C, a (τ (.inl c)) c) * ∏ l, r (τ (.inr l)) =
      ∑ x : I → V, (∏ i, a i (x i)) *
        if (∀ c : C, x (τ (.inl c)) = c) ∧ ∀ l, x (τ (.inr l)) ∉ C then 1 else 0 := by
    let s : C ⊕ Fin k → Finset V := Sum.elim (fun c ↦ {c.1}) fun _ ↦ univ.filter (· ∉ C)
    have h4 : (∏ c : C, a (τ (.inl c)) c) * ∏ l, r (τ (.inr l)) =
        ∏ i, ∑ v ∈ s (τ.symm i), a i v := by
      rw [← τ.prod_comp, Fintype.prod_sum_type]
      simp [s, r]
    rw [h4, prod_univ_sum]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext x
    rw [Fintype.mem_piFinset, ← τ.forall_congr_right]
    simp [s, Sum.forall]
  have h5 : (k : ℝ) ^ k * B.permanent = k.factorial *
      ∑ x : I → V with ∀ c ∈ C, ∃! i, x i = c, ∏ i, a i (x i) := by
    rw [h2]
    simp only [h3]
    rw [sum_comm, sum_filter, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← mul_sum, sum_boole, card_equiv hk x]
    split_ifs <;> simp [mul_comm]
  refine ⟨B, hB, ?_, fun h i c hc ↦ ?_, fun h i j ↦ ?_⟩
  · have h7 : ((#C + k).factorial : ℝ) = k.factorial * (#C + k).descFactorial #C := by
      have := Nat.factorial_mul_descFactorial (Nat.le_add_right #C k)
      rw [Nat.add_sub_cancel_left] at this
      exact_mod_cast this.symm
    rw [flat, hk, Nat.add_sub_cancel_left, h7]
    linear_combination -((#C + k).descFactorial #C / ((#C + k : ℕ) : ℝ) ^ (#C + k)) * h5
  · simpa [B, b] using h i (e (.inl ⟨c, hc⟩))
  · change b i (e.symm j) = _
    rcases e.symm j with c | l
    · exact h i c c.2
    · have h0 : (k : ℝ) ≠ 0 := by exact_mod_cast l.pos.ne'
      have h1 := hr i
      rw [sum_congr rfl (h i), sum_const, nsmul_eq_mul, hk] at h1
      change r i / k = _
      rw [hk]
      push_cast at h1 ⊢
      field_simp at h1 ⊢
      linarith

variable {a : I → V → ℝ} {C : Finset V}

open scoped Classical in
/-- **A set of private colours.** -/
theorem private_set_le (a : I → V → ℝ) (nonneg : ∀ i v, 0 ≤ a i v)
    (row : ∀ i, ∑ v, a i v = 1) (C : Finset V) (column : ∀ c ∈ C, ∑ i, a i c = 1) :
    flat (Fintype.card I) #C ≤
      ∑ x : I → V with ∀ c ∈ C, ∃! i, x i = c, ∏ i, a i (x i) := by
  obtain ⟨hC, B, hB, h, -⟩ := exists_matrix a nonneg row C column
  refine le_of_mul_le_mul_right (h ▸ mul_le_mul_of_nonneg_left
    (Gurvits.factorial_div_pow_le_permanent hB) (flat_pos hC).le) (factorial_div_pow_pos _)

open scoped Classical in
/-- **Equality for a set of private colours.** -/
theorem private_set_eq_iff (nonneg : ∀ i v, 0 ≤ a i v) (row : ∀ i, ∑ v, a i v = 1)
    (column : ∀ c ∈ C, ∑ i, a i c = 1) :
    ∑ x : I → V with ∀ c ∈ C, ∃! i, x i = c, ∏ i, a i (x i) = flat (Fintype.card I) #C ↔
      ∀ i, ∀ c ∈ C, a i c = 1 / Fintype.card I := by
  obtain ⟨hC, B, hB, h, hB'⟩ := exists_matrix a nonneg row C column
  rw [← hB', ← Gurvits.permanent_eq_iff hB, ← mul_left_inj' (factorial_div_pow_pos _).ne', h,
    mul_right_inj' (flat_pos hC).ne']

open scoped Classical in
/-- The number of private colours is the number of private rows. -/
lemma card_private (x : I → V) :
    #{c : V | ∃! i, x i = c} = #{i : I | ∀ j, x j = x i → j = i} := by
  symm
  refine card_bij (fun i _ ↦ x i) (fun i hi ↦ ?_) (fun i _ j hj h ↦ ?_) fun c hc ↦ ?_
  · exact mem_filter.mpr ⟨mem_univ _, i, rfl, (mem_filter.mp hi).2⟩
  · exact (mem_filter.mp hj).2 i h
  · obtain ⟨i, rfl, hi⟩ := (mem_filter.mp hc).2
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩

open scoped Classical in
/-- The mean number of sets of `m` private rows, as a sum over the sets of `m` colours. -/
lemma sum_choose_private (A : Matrix I I ℝ) (m : ℕ) :
    ∑ x : I → I, (∏ i, A i (x i)) * ((#{i : I | ∀ j, x j = x i → j = i}).choose m : ℝ) =
      ∑ C ∈ powersetCard m univ, ∑ x : I → I with ∀ c ∈ C, ∃! i, x i = c, ∏ i, A i (x i) := by
  have h (x : I → I) : ((#{i : I | ∀ j, x j = x i → j = i}).choose m : ℝ) =
      ∑ C ∈ powersetCard m univ, if ∀ c ∈ C, ∃! i, x i = c then 1 else 0 := by
    rw [← card_private, ← card_powersetCard, sum_boole]
    congr 2
    ext C
    simp only [mem_powersetCard, mem_filter, true_and, subset_iff, mem_univ]
    tauto
  simp only [h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun C _ ↦ ?_
  rw [sum_filter]
  simp

/-- The bound for private rows as a sum over the sets of `m` colours. -/
lemma sum_flat (I : Type*) [Fintype I] (m : ℕ) :
    ∑ C ∈ powersetCard m (univ : Finset I), flat (Fintype.card I) #C =
      ((Fintype.card I).choose m : ℝ) * flat (Fintype.card I) m := by
  rw [sum_congr rfl fun C hC ↦ by rw [(mem_powersetCard.mp hC).2], sum_const, card_powersetCard,
    card_univ, nsmul_eq_mul]

open scoped Classical in
/-- **Private rows.** -/
theorem private_rows_le {A : Matrix I I ℝ} (hA : A ∈ doublyStochastic ℝ I) (m : ℕ) :
    ((Fintype.card I).choose m : ℝ) * flat (Fintype.card I) m ≤ ∑ x : I → I, (∏ i, A i (x i)) *
      ((#{i : I | ∀ j, x j = x i → j = i}).choose m : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := mem_doublyStochastic_iff_sum.mp hA
  rw [sum_choose_private, ← sum_flat]
  exact sum_le_sum fun C _ ↦ private_set_le A h1 h2 C fun c _ ↦ h3 c

open scoped Classical in
/-- **Equality for private rows.** -/
theorem private_rows_eq_iff {A : Matrix I I ℝ} (hA : A ∈ doublyStochastic ℝ I) {m : ℕ}
    (h0 : 1 ≤ m) (hm : m ≤ Fintype.card I) :
    ∑ x : I → I, (∏ i, A i (x i)) * ((#{i : I | ∀ j, x j = x i → j = i}).choose m : ℝ) =
        ((Fintype.card I).choose m : ℝ) * flat (Fintype.card I) m ↔
      ∀ i j, A i j = 1 / Fintype.card I := by
  obtain ⟨h1, h2, h3⟩ := mem_doublyStochastic_iff_sum.mp hA
  rw [sum_choose_private, ← sum_flat, eq_comm,
    sum_eq_sum_iff_of_le fun C _ ↦ private_set_le A h1 h2 C fun c _ ↦ h3 c]
  have h (C : Finset I) := private_set_eq_iff (C := C) h1 h2 fun c _ ↦ h3 c
  refine ⟨fun h4 i j ↦ ?_, fun h4 C _ ↦ ((h C).mpr fun i c _ ↦ h4 i c).symm⟩
  obtain ⟨C, hj, -, hC⟩ := exists_subsuperset_card_eq (n := m)
    (singleton_subset_iff.mpr (mem_univ j))
    (by rwa [card_singleton]) (by rwa [card_univ])
  exact (h C).mp (h4 C (mem_powersetCard_univ.mpr hC)).symm i j (singleton_subset_iff.mp hj)

end PrivateColours

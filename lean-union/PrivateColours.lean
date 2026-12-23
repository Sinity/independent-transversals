module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.Finset.Powerset
import Gurvits.Permanent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding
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

These are the values for the matrix with all entries `1 / n`. The proof uses van der Waerden's bound
for permanents, the theorem of Egorychev and Falikman.
-/

@[expose] public section

open Finset Function

namespace PrivateColours

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]

/-- The value for the matrix with all entries `1 / n`. -/
noncomputable def flat (n m : ℕ) : ℝ := (n.descFactorial m : ℝ) * (n - m : ℕ) ^ (n - m) / n ^ n

open scoped Classical in
/-- At most `k !` ways to give the rows outside the colours of `C` the `k` additional columns. -/
lemma card_equiv_le {k : ℕ} (C : Finset V) (x : I → V) :
    #{τ : C ⊕ Fin k ≃ I | (∀ c : C, x (τ (.inl c)) = c) ∧ ∀ l, x (τ (.inr l)) ∉ C} ≤
      if ∀ c ∈ C, ∃! i, x i = c then k.factorial else 0 := by
  rcases (univ.filter fun τ : C ⊕ Fin k ≃ I ↦
    (∀ c : C, x (τ (.inl c)) = c) ∧ ∀ l, x (τ (.inr l)) ∉ C).eq_empty_or_nonempty with h | ⟨τ₀, h⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  have old {τ : C ⊕ Fin k ≃ I} (hτ : τ ∈ univ.filter fun τ : C ⊕ Fin k ≃ I ↦
      (∀ c : C, x (τ (.inl c)) = c) ∧ ∀ l, x (τ (.inr l)) ∉ C) (c : C) (i : I) (hi : x i = c) :
      i = τ (.inl c) := by
    have hτ := (mem_filter.mp hτ).2
    obtain ⟨j, rfl⟩ := τ.surjective i
    rcases j with d | l
    · rw [show d = c from Subtype.ext ((hτ.1 d).symm.trans hi)]
    · exact absurd (hi ▸ c.2) (hτ.2 l)
  have h0 := (mem_filter.mp h).2
  rw [ite_eq_left fun c hc ↦ ⟨τ₀ (.inl ⟨c, hc⟩), h0.1 ⟨c, hc⟩, fun i hi ↦ old h ⟨c, hc⟩ i hi⟩]
  calc _ ≤ #(univ : Finset (Fin k ↪ Fin k)) := ?_
    _ = k.factorial := by rw [card_univ, Fintype.card_embedding_eq]; simp [Nat.descFactorial_self]
  have right {τ : C ⊕ Fin k ≃ I} (hτ : τ ∈ univ.filter fun τ : C ⊕ Fin k ≃ I ↦
      (∀ c : C, x (τ (.inl c)) = c) ∧ ∀ l, x (τ (.inr l)) ∉ C) (l : Fin k) :
      ∃ l', τ₀ (.inr l') = τ (.inr l) := by
    obtain ⟨j, hj⟩ := τ₀.surjective (τ (.inr l))
    rcases j with d | l'
    · refine absurd ?_ ((mem_filter.mp hτ).2.2 l)
      rw [← hj, h0.1 d]
      exact d.2
    · exact ⟨l', hj⟩
  choose! g hg using fun (τ : C ⊕ Fin k ≃ I) (hτ : τ ∈ univ.filter fun τ : C ⊕ Fin k ≃ I ↦
      (∀ c : C, x (τ (.inl c)) = c) ∧ ∀ l, x (τ (.inr l)) ∉ C) ↦ right hτ
  let G (τ : C ⊕ Fin k ≃ I) : Fin k ↪ Fin k :=
    if hτ : Injective (g τ) then ⟨g τ, hτ⟩ else .refl _
  have hG {τ : C ⊕ Fin k ≃ I} (hτ : τ ∈ univ.filter fun τ : C ⊕ Fin k ≃ I ↦
      (∀ c : C, x (τ (.inl c)) = c) ∧ ∀ l, x (τ (.inr l)) ∉ C) (l : Fin k) :
      τ₀ (.inr (G τ l)) = τ (.inr l) := by
    have : Injective (g τ) := fun l l' hl ↦ by
      have h1 := (hg τ hτ l).symm.trans ((congrArg (fun a ↦ τ₀ (.inr a)) hl).trans (hg τ hτ l'))
      exact Sum.inr_injective (τ.injective h1)
    simp only [G, this, dite_true]
    exact hg τ hτ l
  refine card_le_card_of_injOn G (fun _ _ ↦ mem_coe.mpr (mem_univ _)) fun τ hτ τ' hτ' h1 ↦ ?_
  refine Equiv.ext fun j ↦ ?_
  rcases j with c | l
  · exact old hτ' c _ ((mem_filter.mp hτ).2.1 c)
  · rw [← hG hτ, ← hG hτ', h1]

open scoped Classical in
/-- **A set of private colours.** -/
theorem private_set_le (a : I → V → ℝ) (nonneg : ∀ i v, 0 ≤ a i v)
    (row : ∀ i, ∑ v, a i v = 1) (C : Finset V) (column : ∀ c ∈ C, ∑ i, a i c = 1) :
    flat (Fintype.card I) #C ≤
      ∑ x : I → V with ∀ c ∈ C, ∃! i, x i = c, ∏ i, a i (x i) := by
  have hC : (#C : ℝ) ≤ Fintype.card I := by
    have h1 : ∑ c ∈ C, ∑ i, a i c = #C := by rw [sum_congr rfl column]; simp
    have h2 : ∑ i : I, ∑ v, a i v = Fintype.card I := by simp [row]
    rw [← h1, ← h2, sum_comm]
    exact sum_le_sum fun i _ ↦ sum_le_univ_sum_of_nonneg (nonneg i)
  have hC : #C ≤ Fintype.card I := by exact_mod_cast hC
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
  have h1 := Gurvits.factorial_div_pow_le_permanent hB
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
  have h5 : (k : ℝ) ^ k * B.permanent ≤ k.factorial *
      ∑ x : I → V with ∀ c ∈ C, ∃! i, x i = c, ∏ i, a i (x i) := by
    rw [h2]
    simp only [h3]
    rw [sum_comm, sum_filter, mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    rw [← mul_sum, sum_boole]
    have h6 : (#{τ : C ⊕ Fin k ≃ I | (∀ c : C, x (τ (.inl c)) = c) ∧ ∀ l, x (τ (.inr l)) ∉ C} : ℝ)
        ≤ if ∀ c ∈ C, ∃! i, x i = c then k.factorial else 0 := by
      exact_mod_cast card_equiv_le C x
    refine (mul_le_mul_of_nonneg_left h6 (prod_nonneg fun i _ ↦ nonneg i _)).trans (le_of_eq ?_)
    split_ifs <;> ring
  have h6 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h5)) h6
  have h7 : ((#C + k).factorial : ℝ) = k.factorial * (#C + k).descFactorial #C := by
    have := Nat.factorial_mul_descFactorial (Nat.le_add_right #C k)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this.symm
  rw [flat, hk, Nat.add_sub_cancel_left, h7]
  ring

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
/-- **Private rows.** -/
theorem private_rows_le {A : Matrix I I ℝ} (hA : A ∈ doublyStochastic ℝ I) (m : ℕ) :
    ((Fintype.card I).choose m : ℝ) * flat (Fintype.card I) m ≤ ∑ x : I → I, (∏ i, A i (x i)) *
      ((#{i : I | ∀ j, x j = x i → j = i}).choose m : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := mem_doublyStochastic_iff_sum.mp hA
  have h4 (x : I → I) : ((#{i : I | ∀ j, x j = x i → j = i}).choose m : ℝ) =
      ∑ C ∈ powersetCard m univ, if ∀ c ∈ C, ∃! i, x i = c then 1 else 0 := by
    rw [← card_private, ← card_powersetCard, sum_boole]
    congr 2
    ext C
    simp only [mem_powersetCard, mem_filter, true_and, subset_iff, mem_univ]
    tauto
  simp only [h4, mul_sum]
  rw [sum_comm, ← card_univ, ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun C hC ↦ ?_
  have h5 := private_set_le A h1 h2 C fun c _ ↦ h3 c
  rw [(mem_powersetCard.mp hC).2, sum_filter] at h5
  simpa using h5

end PrivateColours

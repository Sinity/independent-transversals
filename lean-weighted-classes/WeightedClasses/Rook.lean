module

public import Mathlib.Analysis.Convex.Birkhoff
public import PerfectRows.Polytope

/-!
# The graph "same row or same column" is perfect

The vertices are the entries `(i, j)` of a matrix. This is the line graph of a complete bipartite
graph, and its induced subgraphs are the line graphs of all bipartite graphs. That it is perfect is
Kőnig's theorem on edge colourings (`exists_colouring`). The matching that meets all vertices of
largest degree comes from Birkhoff's theorem.
-/

@[expose] public noncomputable section
open Finset
open scoped Classical
namespace WeightedClasses

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Two different entries are adjacent if they are in the same row or in the same column. -/
def rook (ι J : Type*) : SimpleGraph (ι × J) :=
  SimpleGraph.fromRel fun u v => u.1 = v.1 ∨ u.2 = v.2

omit [Fintype ι] [Fintype J] in
theorem rook_adj {u v : ι × J} : (rook ι J).Adj u v ↔ u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2) := by
  simp only [rook, SimpleGraph.fromRel_adj, eq_comm (a := v.1), eq_comm (a := v.2), or_self]

/-- A matching in `U` that meets every row and every column of degree `k`. -/
theorem exists_matching {U : ι → J → Prop} {k : ℕ} (hk : 0 < k) (hr : ∀ i, #{j | U i j} ≤ k)
    (hc : ∀ j, #{i | U i j} ≤ k) : ∃ m : ι → J → Prop, (∀ i j, m i j → U i j) ∧
      (∀ i j j', m i j → m i j' → j = j') ∧ (∀ i i' j, m i j → m i' j → i = i') ∧
      (∀ i, #{j | U i j} = k → ∃ j, m i j) ∧ ∀ j, #{i | U i j} = k → ∃ i, m i j := by
  have k0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let A : Matrix ι J ℝ := fun i j => if U i j then 1 else 0
  let N : Matrix (ι ⊕ J) (ι ⊕ J) ℝ := Matrix.fromBlocks
    (Matrix.diagonal fun i => (k : ℝ) - #{j | U i j}) A A.transpose
    (Matrix.diagonal fun j => (k : ℝ) - #{i | U i j})
  have hr' : ∀ i, (0 : ℝ) ≤ k - #{j | U i j} := fun i => sub_nonneg.mpr (by exact_mod_cast hr i)
  have hc' : ∀ j, (0 : ℝ) ≤ k - #{i | U i j} := fun j => sub_nonneg.mpr (by exact_mod_cast hc j)
  have A0 : ∀ i j, 0 ≤ A i j := fun i j => by simp only [A]; split_ifs <;> norm_num
  have N11 : ∀ i i', N (Sum.inl i) (Sum.inl i') = if i = i' then (k : ℝ) - #{j | U i j} else 0 :=
    fun i i' => rfl
  have N12 : ∀ i j, N (Sum.inl i) (Sum.inr j) = if U i j then 1 else 0 := fun i j => rfl
  have N21 : ∀ j i, N (Sum.inr j) (Sum.inl i) = if U i j then 1 else 0 := fun j i => rfl
  have N22 : ∀ j j', N (Sum.inr j) (Sum.inr j') = if j = j' then (k : ℝ) - #{i | U i j} else 0 :=
    fun j j' => rfl
  have hN : (k : ℝ)⁻¹ • N ∈ doublyStochastic ℝ (ι ⊕ J) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun x y => mul_nonneg (inv_nonneg.mpr k0.le) ?_, fun x => ?_, fun y => ?_⟩
    · rcases x with i | j <;> rcases y with i' | j'
      · rw [N11]
        split_ifs
        exacts [hr' i, le_rfl]
      · exact A0 i j'
      · exact A0 i' j
      · rw [N22]
        split_ifs
        exacts [hc' j, le_rfl]
    · simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum]
      rw [inv_mul_eq_one₀ k0.ne', Fintype.sum_sum_type]
      rcases x with i | j
      · simp only [N11, N12, sum_ite_eq, mem_univ, ite_true, sum_boole]; ring
      · simp only [N21, N22, sum_ite_eq, mem_univ, ite_true, sum_boole]; ring
    · simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum]
      rw [inv_mul_eq_one₀ k0.ne', Fintype.sum_sum_type]
      rcases y with i | j
      · simp only [N11, N21, sum_ite_eq', mem_univ, ite_true, sum_boole]; ring
      · simp only [N12, N22, sum_ite_eq', mem_univ, ite_true, sum_boole]; ring
  obtain ⟨w, w0, w1, hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hN
  obtain ⟨σ, hσ⟩ : ∃ σ, w σ ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at w1
  have pos : ∀ x, N x (σ x) ≠ 0 := by
    intro x h
    have h1 := congrFun (congrFun hw x) (σ x)
    rw [Matrix.smul_apply, h, smul_zero, Matrix.sum_apply] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun τ _ => by
      simp only [Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_apply]
      exact mul_nonneg (w0 τ) (by split_ifs <;> norm_num)).mp h1 σ (mem_univ σ)
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply] at h2
    exact hσ h2
  refine ⟨fun i j => σ (Sum.inl i) = Sum.inr j, fun i j h => ?_, fun i j j' h h' => ?_,
    fun i i' j h h' => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · have h1 := pos (Sum.inl i)
    rw [show σ (Sum.inl i) = Sum.inr j from h, N12] at h1
    by_contra h2
    exact h1 (ite_eq_right h2)
  · exact Sum.inr_injective (h.symm.trans h')
  · exact Sum.inl_injective (σ.injective (h.trans h'.symm))
  · have h1 := pos (Sum.inl i)
    rcases h : σ (Sum.inl i) with i' | j
    · rw [h] at h1
      refine absurd ?_ h1
      rw [N11, hi, sub_self, ite_self]
    · exact ⟨j, h⟩
  · have h1 := pos (σ.symm (Sum.inr j))
    rw [Equiv.apply_symm_apply] at h1
    rcases h : σ.symm (Sum.inr j) with i | j'
    · exact ⟨i, show σ (Sum.inl i) = Sum.inr j by rw [← h, Equiv.apply_symm_apply]⟩
    · rw [h] at h1
      refine absurd ?_ h1
      rw [N22]
      split_ifs with h2
      · rw [h2, hj, sub_self]
      · rfl

/-- **Kőnig's theorem.** If every row and every column of `U` has at most `k` entries, then `U` has
an edge colouring with `k` colours. -/
theorem exists_colouring : ∀ (k : ℕ) (U : ι → J → Prop), (∀ i, #{j | U i j} ≤ k) →
    (∀ j, #{i | U i j} ≤ k) → ∃ c : ι → J → ℕ, (∀ i j, U i j → c i j < k) ∧
      (∀ i j j', U i j → U i j' → c i j = c i j' → j = j') ∧
      ∀ i i' j, U i j → U i' j → c i j = c i' j → i = i' := by
  intro k
  induction k with
  | zero =>
    intro U hr _
    have h : ∀ i j, ¬U i j := fun i j h => by
      have h1 := card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, h⟩⟩
      exact absurd (h1.trans_le (hr i)) (lt_irrefl 0)
    exact ⟨fun _ _ => 0, fun i j hU => absurd hU (h i j), fun i j _ hU => absurd hU (h i j),
      fun i _ j hU => absurd hU (h i j)⟩
  | succ k ih =>
    intro U hr hc
    obtain ⟨m, hmU, m1, m2, m3, m4⟩ := exists_matching k.succ_pos hr hc
    have r1 : ∀ i, #{j | U i j ∧ ¬m i j} ≤ k := fun i => by
      have hsub : ({j | U i j ∧ ¬m i j} : Finset J) ⊆ ({j | U i j} : Finset J) :=
        fun j hj => mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.1⟩
      rcases (hr i).lt_or_eq with h | h
      · exact (card_le_card hsub).trans (Nat.lt_succ_iff.mp h)
      · obtain ⟨j, hj⟩ := m3 i h
        have := card_lt_card (hsub.ssubset_of_mem_notMem
          (mem_filter.mpr ⟨mem_univ j, hmU i j hj⟩) fun h' => (mem_filter.mp h').2.2 hj)
        omega
    have r2 : ∀ j, #{i | U i j ∧ ¬m i j} ≤ k := fun j => by
      have hsub : ({i | U i j ∧ ¬m i j} : Finset ι) ⊆ ({i | U i j} : Finset ι) :=
        fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.1⟩
      rcases (hc j).lt_or_eq with h | h
      · exact (card_le_card hsub).trans (Nat.lt_succ_iff.mp h)
      · obtain ⟨i, hi⟩ := m4 j h
        have := card_lt_card (hsub.ssubset_of_mem_notMem
          (mem_filter.mpr ⟨mem_univ i, hmU i j hi⟩) fun h' => (mem_filter.mp h').2.2 hi)
        omega
    obtain ⟨c, c1, c2, c3⟩ := ih (fun i j => U i j ∧ ¬m i j)
      (fun i => by convert r1 i) fun j => by convert r2 j
    refine ⟨fun i j => if m i j then k else c i j, fun i j hU => ?_, fun i j j' h h' e => ?_,
      fun i i' j h h' e => ?_⟩
    · dsimp only
      split_ifs with hm
      · omega
      · have := c1 i j ⟨hU, hm⟩
        omega
    · dsimp only at e
      split_ifs at e with a b b
      · exact m1 i j j' a b
      · have := c1 i j' ⟨h', b⟩
        omega
      · have := c1 i j ⟨h, a⟩
        omega
      · exact c2 i j j' ⟨h, a⟩ ⟨h', b⟩ e
    · dsimp only at e
      split_ifs at e with a b b
      · exact m2 i i' j a b
      · have := c1 i' j ⟨h', b⟩
        omega
      · have := c1 i j ⟨h, a⟩
        omega
      · exact c3 i i' j ⟨h, a⟩ ⟨h', b⟩ e

/-- **The graph "same row or same column" is perfect.** -/
theorem rook_perfect : PerfectRows.Perfect (rook ι J) := by
  intro S
  refine le_antisymm ?_ SimpleGraph.cliqueNum_le_chromaticNumber
  set k := ((rook ι J).induce S).cliqueNum with hk
  have r1 : ∀ i, #{j | (i, j) ∈ S} ≤ k := fun i => by
    have hcl : ((rook ι J).induce S).IsClique
        ((univ.filter fun v : S => v.1.1 = i : Finset S) : Set S) := fun u hu v hv huv => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      exact rook_adj.mpr ⟨fun h => huv (Subtype.ext h), Or.inl (hu.trans hv.symm)⟩
    refine le_trans ?_ hcl.card_le_cliqueNum
    refine card_le_card_of_surjOn (fun v => v.1.2) fun j hj => ?_
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
    exact ⟨⟨(i, j), hj⟩, by simp, rfl⟩
  have r2 : ∀ j, #{i | (i, j) ∈ S} ≤ k := fun j => by
    have hcl : ((rook ι J).induce S).IsClique
        ((univ.filter fun v : S => v.1.2 = j : Finset S) : Set S) := fun u hu v hv huv => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      exact rook_adj.mpr ⟨fun h => huv (Subtype.ext h), Or.inr (hu.trans hv.symm)⟩
    refine le_trans ?_ hcl.card_le_cliqueNum
    refine card_le_card_of_surjOn (fun v => v.1.1) fun i hi => ?_
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
    exact ⟨⟨(i, j), hi⟩, by simp, rfl⟩
  obtain ⟨c, c1, c2, c3⟩ := exists_colouring k (fun i j => (i, j) ∈ S) r1 r2
  refine SimpleGraph.chromaticNumber_le_iff_colorable.mpr
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v.1.1 v.1.2, c1 _ _ v.2⟩) ?_⟩
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, hv⟩ h e
  have e' : c i j = c i' j' := congrArg Fin.val e
  obtain ⟨hne, h | h⟩ := rook_adj.mp (show (rook ι J).Adj (i, j) (i', j') from h)
  · dsimp only at h
    subst h
    exact hne (by rw [c2 i j j' hu hv e'])
  · dsimp only at h
    subst h
    exact hne (by rw [c3 i i' j hu hv e'])

end WeightedClasses

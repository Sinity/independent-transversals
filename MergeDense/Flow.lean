module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flows between two rows

`exists_flow` is the theorem of maximal flow and minimal cut for two rows with real capacities. A
flow with the largest total is compared with the directions in which it can be changed: a row or
column is in the cut if some change frees one unit there. `exists_coupling` turns a flow that misses
the mass `φ` into a coupling that exceeds the capacities by mass at most `φ`.
-/

public section

namespace MergeDense.Internal

open Finset Filter Topology

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A constraint that holds, and is not violated to first order if it is sharp. -/
private theorem eventually_add_mul_le {a b p : ℝ} (h : a ≤ b) (hp : a = b → p ≤ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), a + ε * p ≤ b := by
  rcases h.eq_or_lt with h | h
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    nlinarith [hp h, Set.mem_Ioi.mp hε]
  · have hc : Tendsto (fun ε : ℝ ↦ a + ε * p) (𝓝[>] 0) (𝓝 (a + 0 * p)) :=
      ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [zero_mul, add_zero] at hc
    exact (hc.eventually_lt_const h).mono fun _ ↦ le_of_lt

/-- **Maximal flow and minimal cut.** -/
theorem exists_flow {μ : I → ℝ} {ν : J → ℝ} {c : I → J → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hν : ∀ j, 0 ≤ ν j) (hc : ∀ i j, 0 ≤ c i j) :
    ∃ σ : I → J → ℝ, (∀ i j, 0 ≤ σ i j) ∧ (∀ i j, σ i j ≤ c i j) ∧ (∀ i, ∑ j, σ i j ≤ μ i) ∧
      (∀ j, ∑ i, σ i j ≤ ν j) ∧ ∃ (S : Finset I) (T : Finset J),
        ∑ i, μ i - ∑ i ∈ S, μ i + (∑ j, ν j - ∑ j ∈ T, ν j) + ∑ i ∈ S, ∑ j ∈ T, c i j
          ≤ ∑ i, ∑ j, σ i j := by
  classical
  let F : Set (I → J → ℝ) := (Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ Set.Icc 0 (c i j)) ∩
    ({σ | ∀ i, ∑ j, σ i j ≤ μ i} ∩ {σ | ∀ j, ∑ i, σ i j ≤ ν j})
  have hF : IsCompact F := by
    refine (isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ isCompact_Icc).inter_right ?_
    refine IsClosed.inter ?_ ?_ <;> rw [Set.ofPred_forall]
    · exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
    · exact isClosed_iInter fun j ↦ isClosed_le (by fun_prop) continuous_const
  have hF0 : F.Nonempty := ⟨fun _ _ ↦ 0, fun i _ j _ ↦ ⟨le_rfl, hc i j⟩,
    fun i ↦ by simpa using hμ i, fun j ↦ by simpa using hν j⟩
  obtain ⟨σ, ⟨hbox, hrow, hcol⟩, hmax⟩ := hF.exists_isMaxOn hF0
    (f := fun σ : I → J → ℝ ↦ ∑ i, ∑ j, σ i j) (by fun_prop)
  have h0 : ∀ i j, 0 ≤ σ i j := fun i j ↦ (hbox i trivial j trivial).1
  have h1 : ∀ i j, σ i j ≤ c i j := fun i j ↦ (hbox i trivial j trivial).2
  -- The directions that respect the capacities and the full rows.
  let Dir (δ : I → J → ℝ) : Prop := (∀ i j, σ i j = 0 → 0 ≤ δ i j) ∧
    (∀ i j, σ i j = c i j → δ i j ≤ 0) ∧ ∀ i, ∑ j, σ i j = μ i → ∑ j, δ i j ≤ 0
  have improve : ∀ δ, Dir δ → (∀ j, ∑ i, σ i j = ν j → ∑ i, δ i j ≤ 0) → ∑ i, ∑ j, δ i j ≤ 0 := by
    rintro δ ⟨hd0, hd1, hdr⟩ hdc
    have e0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, -σ i j + ε * -δ i j ≤ 0 :=
      eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
        eventually_add_mul_le (by linarith [h0 i j]) fun h ↦ by linarith [hd0 i j (by linarith)]
    have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, σ i j + ε * δ i j ≤ c i j :=
      eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
        eventually_add_mul_le (h1 i j) (hd1 i j)
    have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ∑ j, σ i j + ε * ∑ j, δ i j ≤ μ i :=
      eventually_all.mpr fun i ↦ eventually_add_mul_le (hrow i) (hdr i)
    have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, ∑ i, σ i j + ε * ∑ i, δ i j ≤ ν j :=
      eventually_all.mpr fun j ↦ eventually_add_mul_le (hcol j) (hdc j)
    obtain ⟨ε, h, h', h'', h''', hε⟩ :=
      (e0.and (e1.and (e2.and (e3.and self_mem_nhdsWithin)))).exists
    have hmem : (fun i j ↦ σ i j + ε * δ i j) ∈ F := by
      refine ⟨fun i _ j _ ↦ ⟨by linarith [h i j], h' i j⟩, fun i ↦ ?_, fun j ↦ ?_⟩
      · simpa only [sum_add_distrib, ← mul_sum] using h'' i
      · simpa only [sum_add_distrib, ← mul_sum] using h''' j
    have hle : ∑ i, ∑ j, (σ i j + ε * δ i j) ≤ ∑ i, ∑ j, σ i j := hmax hmem
    simp only [sum_add_distrib, ← mul_sum] at hle
    exact nonpos_of_mul_nonpos_right (by linarith) hε
  let e (i : I) (j : J) (i' : I) (j' : J) : ℝ := (if i' = i then 1 else 0) * if j' = j then 1 else 0
  have erow : ∀ i j i', ∑ j', e i j i' j' = if i' = i then 1 else 0 := fun i j i' ↦ by
    simp [e]
  have ecol : ∀ i j j', ∑ i', e i j i' j' = if j' = j then 1 else 0 := fun i j j' ↦ by
    simp [e]
  have e_nonneg : ∀ i j i' j', 0 ≤ e i j i' j' := fun i j i' j' ↦ by
    dsimp only [e]
    split_ifs <;> norm_num
  have e_eq_zero : ∀ {i j i' j'}, ¬(i' = i ∧ j' = j) → e i j i' j' = 0 := fun {i j i' j'} h ↦ by
    dsimp only [e]
    split_ifs with h2 h3 <;> simp_all
  -- The rows and columns in which some change frees one unit.
  let P (i : I) : Prop := ∑ j, σ i j < μ i ∨
    ∃ δ, Dir δ ∧ (∀ j, ∑ i', δ i' j = 0) ∧ ∑ j, δ i j ≤ -1
  let Q (j : J) : Prop := ∃ δ, Dir δ ∧ ∀ j', ∑ i, δ i j' = if j' = j then 1 else 0
  have hQ : ∀ j, Q j → ∑ i, σ i j = ν j := by
    rintro j ⟨δ, hδ, hs⟩
    refine (hcol j).antisymm (not_lt.mp fun hlt ↦ ?_)
    have h := improve δ hδ fun j' hj' ↦ by
      rw [hs, ite_eq_right (by rintro rfl; exact hlt.ne hj')]
    rw [sum_comm] at h
    simp only [hs, sum_ite_eq', mem_univ, ite_true] at h
    norm_num at h
  have hPQ : ∀ i j, P i → ¬ Q j → σ i j = c i j := by
    intro i j hP hj
    by_contra hne
    have hzero : ∀ {i' j'}, σ i' j' = c i' j' → e i j i' j' = 0 := fun {i' j'} h ↦
      e_eq_zero fun ⟨h2, h3⟩ ↦ hne (h2 ▸ h3 ▸ h)
    rcases hP with hP | ⟨δ, ⟨hd0, hd1, hdr⟩, hs, hi⟩
    · refine hj ⟨e i j, ⟨fun _ _ _ ↦ e_nonneg _ _ _ _, fun i' j' h ↦ (hzero h).le, fun i' h ↦ ?_⟩,
        ecol i j⟩
      rw [erow, ite_eq_right (by rintro rfl; exact hP.ne h)]
    · refine hj ⟨fun i' j' ↦ δ i' j' + e i j i' j', ⟨fun i' j' h ↦
        add_nonneg (hd0 i' j' h) (e_nonneg _ _ _ _), fun i' j' h ↦ ?_, fun i' h ↦ ?_⟩, fun j' ↦ ?_⟩
      · dsimp only
        rw [hzero h, add_zero]
        exact hd1 i' j' h
      · rw [sum_add_distrib, erow]
        split_ifs with h2
        · subst h2
          linarith
        · linarith [hdr i' h]
      · rw [sum_add_distrib, ecol, hs, zero_add]
  have hQP : ∀ i j, Q j → ¬ P i → σ i j = 0 := by
    rintro i j ⟨δ, ⟨hd0, hd1, hdr⟩, hs⟩ hi
    by_contra hne
    have hfull : ∑ j, σ i j = μ i := (hrow i).antisymm (not_lt.mp fun h ↦ hi (.inl h))
    refine hi (.inr ⟨fun i' j' ↦ δ i' j' - e i j i' j', ⟨fun i' j' h ↦ ?_, fun i' j' h ↦ ?_,
      fun i' h ↦ ?_⟩, fun j' ↦ ?_, ?_⟩)
    · dsimp only
      rw [e_eq_zero fun ⟨h2, h3⟩ ↦ hne (by rw [← h2, ← h3, h]), sub_zero]
      exact hd0 i' j' h
    · linarith [hd1 i' j' h, e_nonneg i j i' j']
    · rw [sum_sub_distrib, erow]
      have := hdr i' h
      split_ifs <;> linarith
    · rw [sum_sub_distrib, ecol, hs, sub_self]
    · rw [sum_sub_distrib, erow, ite_eq_left rfl]
      linarith [hdr i hfull]
  refine ⟨σ, h0, h1, hrow, hcol, univ.filter P, univ.filter fun j ↦ ¬ Q j, ?_⟩
  have a1 : ∑ i, μ i - ∑ i with P i, μ i = ∑ i with ¬ P i, ∑ j, σ i j := by
    rw [← sum_filter_add_sum_filter_not univ P μ, add_sub_cancel_left]
    exact sum_congr rfl fun i hi ↦ ((hrow i).antisymm (not_lt.mp fun h ↦
      (mem_filter.mp hi).2 (.inl h))).symm
  have a2 : ∑ j, ν j - ∑ j with ¬ Q j, ν j = ∑ i with P i, ∑ j with Q j, σ i j := by
    rw [← sum_filter_add_sum_filter_not univ Q ν, add_sub_cancel_right, sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := (mem_filter.mp hj).2
    rw [← hQ j hj', ← sum_filter_add_sum_filter_not univ P fun i ↦ σ i j,
      sum_eq_zero (s := univ.filter fun i ↦ ¬ P i) fun i hi ↦ hQP i j hj' (mem_filter.mp hi).2,
      add_zero]
  have a3 : ∑ i with P i, ∑ j with ¬ Q j, c i j = ∑ i with P i, ∑ j with ¬ Q j, σ i j :=
    sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦
      (hPQ i j (mem_filter.mp hi).2 (mem_filter.mp hj).2).symm
  rw [a1, a2, a3, add_assoc, ← sum_add_distrib]
  simp only [sum_filter_add_sum_filter_not]
  rw [add_comm, sum_filter_add_sum_filter_not]

/-- **Couplings with small excess.** If no pair of sets violates the cut condition by more than `φ`,
then two rows of mass `2` have a coupling that exceeds the capacities `c` by mass at most `φ`. -/
theorem exists_coupling {μ : I → ℝ} {ν : J → ℝ} {c : I → J → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hν : ∀ j, 0 ≤ ν j) (hc : ∀ i j, 0 ≤ c i j) (hμ2 : ∑ i, μ i = 2) (hν2 : ∑ j, ν j = 2) {φ : ℝ}
    (cut : ∀ (S : Finset I) (T : Finset J),
      ∑ i ∈ S, μ i + ∑ j ∈ T, ν j - 2 ≤ ∑ i ∈ S, ∑ j ∈ T, c i j + φ) :
    ∃ τ : I → J → ℝ, (∀ i j, 0 ≤ τ i j) ∧ (∀ i, ∑ j, τ i j = μ i) ∧ (∀ j, ∑ i, τ i j = ν j) ∧
      ∑ i, ∑ j, max 0 (τ i j - c i j) ≤ φ := by
  obtain ⟨σ, h0, h1, hrow, hcol, S, T, hST⟩ := exists_flow hμ hν hc
  have hcut := cut S T
  have ha : ∀ i, 0 ≤ μ i - ∑ j, σ i j := fun i ↦ sub_nonneg.mpr (hrow i)
  have hb : ∀ j, 0 ≤ ν j - ∑ i, σ i j := fun j ↦ sub_nonneg.mpr (hcol j)
  set ρ : ℝ := 2 - ∑ i, ∑ j, σ i j with hρ
  have hsa : ∑ i, (μ i - ∑ j, σ i j) = ρ := by rw [sum_sub_distrib, hμ2]
  have hsb : ∑ j, (ν j - ∑ i, σ i j) = ρ := by rw [sum_sub_distrib, hν2, sum_comm]
  have hρ0 : 0 ≤ ρ := hsa ▸ sum_nonneg fun i _ ↦ ha i
  have hza : ∀ i, (μ i - ∑ j, σ i j) * ρ / ρ = μ i - ∑ j, σ i j := fun i ↦ by
    rcases eq_or_ne ρ 0 with h | h
    · rw [(sum_eq_zero_iff_of_nonneg fun i _ ↦ ha i).mp (hsa.trans h) i (mem_univ i), zero_mul,
        zero_div]
    · exact mul_div_cancel_right₀ _ h
  have hzb : ∀ j, ρ * (ν j - ∑ i, σ i j) / ρ = ν j - ∑ i, σ i j := fun j ↦ by
    rcases eq_or_ne ρ 0 with h | h
    · rw [(sum_eq_zero_iff_of_nonneg fun j _ ↦ hb j).mp (hsb.trans h) j (mem_univ j), mul_zero,
        zero_div]
    · exact mul_div_cancel_left₀ _ h
  have hrest : ∀ i j, 0 ≤ (μ i - ∑ j, σ i j) * (ν j - ∑ i, σ i j) / ρ := fun i j ↦
    div_nonneg (mul_nonneg (ha i) (hb j)) hρ0
  have hrestrow : ∀ i, ∑ j, (μ i - ∑ j, σ i j) * (ν j - ∑ i, σ i j) / ρ = μ i - ∑ j, σ i j :=
    fun i ↦ by rw [← sum_div, ← mul_sum, hsb, hza]
  refine ⟨fun i j ↦ σ i j + (μ i - ∑ j, σ i j) * (ν j - ∑ i, σ i j) / ρ,
    fun i j ↦ add_nonneg (h0 i j) (hrest i j), fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [sum_add_distrib, hrestrow, add_sub_cancel]
  · rw [sum_add_distrib, ← sum_div, ← sum_mul, hsa, hzb, add_sub_cancel]
  · calc _ ≤ ∑ i, ∑ j, (μ i - ∑ j, σ i j) * (ν j - ∑ i, σ i j) / ρ :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
            max_le (hrest i j) (by linarith [h1 i j])
      _ = ρ := by simp only [hrestrow, hsa]
      _ ≤ φ := by
          rw [hμ2, hν2] at hST
          linarith

end MergeDense.Internal

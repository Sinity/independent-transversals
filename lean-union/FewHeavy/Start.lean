module

public import FewHeavy.Sample
public import Prescribed.Exchange

/-!
# An independent transversal with few heavy labels in a regular sample

In a regular sample all labels get the same weight, a little less than `1 / k`. By the theorem on
prescribed probabilities some random partial transversal contains every label of the sample with
this probability. It misses few rows on average and has few labels in `H`. So one of its values
misses no row and has at most `3 h / 2 + 1` labels in `H`.
-/

@[expose] public section

namespace ShortRows

open Finset
open scoped Classical

variable {R V : Type*} [Fintype R] [Fintype V] {row : V → R} {adj : V → V → Prop}

/-- Some value with positive probability is at most the mean. -/
theorem exists_le_mean {F : Finset (Finset V)} {μ : Finset V → ℝ} (hμ : Prescribed.IsLaw F μ)
    (f : Finset V → ℝ) : ∃ S, μ S ≠ 0 ∧ f S ≤ ∑ S, μ S * f S := by
  by_contra! hcon
  set m := ∑ S, μ S * f S with hm
  have h0 : 0 < ∑ S, μ S * (f S - m) := by
    obtain ⟨S, hS⟩ : ∃ S, μ S ≠ 0 := by
      by_contra! h
      have := hμ.total
      simp [h] at this
    refine sum_pos' (fun T _ ↦ ?_) ⟨S, mem_univ S, ?_⟩
    · by_cases hT : μ T = 0
      · simp [hT]
      · exact mul_nonneg (hμ.nonneg T) (sub_nonneg.mpr (hcon T hT).le)
    · exact mul_pos (lt_of_le_of_ne (hμ.nonneg S) hS.symm) (sub_pos.mpr (hcon S hS))
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ.total, one_mul] at h0
  linarith

variable {r : ℕ} [Nonempty R]

/-- **The start.** -/
theorem Joint.exists_full_of_regular (hJ : Joint row adj r) {H P : Finset V} {h k : ℝ}
    (hh : 0 ≤ h) (hk : 0 < k) (hP : Regular row adj H k h P) :
    ∃ Y, Full row adj Y ∧ Y ⊆ P ∧ (#(Y ∩ H) : ℝ) ≤ 3 / 2 * h + 1 := by
  set n := Fintype.card R with hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos (α := R)
  set β : ℝ := 1 + 1 / (6 * n) with hβ
  have hβ0 : 0 < β := by positivity
  let G : SimpleGraph V :=
    { Adj := adj
      symm := ⟨hJ.symm⟩
      loopless := ⟨fun v e ↦ hJ.ne v v e rfl⟩ }
  -- the weights of the labels
  let w : V → ℝ := fun v ↦ if v ∈ P then 1 / (k * β) else 0
  have hw : ∀ s : Finset V, ∑ v ∈ s, w v = #(P ∩ s) / (k * β) := by
    intro s
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, inter_comm]; ring
  have hw1 : ∀ s : Finset V, (#(P ∩ s) : ℝ) ≤ k * β → ∑ v ∈ s, w v ≤ 1 := fun s hs ↦ by
    rw [hw]; exact (div_le_one (by positivity)).mpr hs
  have hfil : ∀ q : V → Prop, P ∩ univ.filter q = P.filter q := fun q ↦ by ext; simp
  have hsupp : ∀ {v}, 0 < w v → v ∈ P := fun {v} hv ↦ by
    by_contra hvP
    simp [w, hvP] at hv
  obtain ⟨μ, hμ, hmar⟩ := Prescribed.exists_law (G := G) (row := row) (p := w)
    (fun v ↦ by dsimp only [w]; split_ifs <;> positivity)
    (fun s ↦ hw1 _ (by rw [hfil]; exact hP.rows s))
    fun x y hxy hx hy ↦ hw1 _ ((Nat.cast_le.mpr (card_le_card fun v hv ↦ mem_filter.mpr
      ⟨(mem_inter.mp hv).1, (mem_filter.mp (mem_inter.mp hv).2).2⟩)).trans
        (hP.union x (hsupp hx) y (hsupp hy) hxy))
  -- a missing row costs `M`, a label in `H` costs `1`
  set M := 2 * (h + 1) with hM
  obtain ⟨Y, hY0, hYle⟩ := exists_le_mean hμ fun S ↦ ∑ v ∈ S, ((if v ∈ H then 1 else 0) - M)
  rw [← Prescribed.sum_mul_marginal] at hYle
  have hval : ∀ S : Finset V, ∑ v ∈ S, ((if v ∈ H then (1 : ℝ) else 0) - M)
      = #(S ∩ H) - M * #S := fun S ↦ by
    rw [sum_sub_distrib, sum_ite_mem, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  have hmean : ∑ v, Prescribed.marginal μ v * ((if v ∈ H then (1 : ℝ) else 0) - M)
      = (#(P ∩ H) - M * #P) / (k * β) := by
    simp_rw [hmar, mul_sub, sum_sub_distrib, ← sum_mul, mul_ite, mul_one, mul_zero]
    rw [sum_ite_mem, univ_inter, hw, hw, inter_univ]; ring
  have hbound : (#(P ∩ H) - M * #P) / (k * β) ≤ h + 1 / 12 - M * (n - 1 / 4) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := hP.few
    have h2 := mul_le_mul_of_nonneg_left hP.total (by positivity : 0 ≤ M)
    have h3 : (n - 1 / 4) * β ≤ n - 1 / 12 := by
      have : (n : ℝ) * (1 / (6 * n)) = 1 / 6 := by field_simp
      have : 0 ≤ 1 / (6 * (n : ℝ)) := by positivity
      rw [hβ]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ k * M)
    have h5 : k * (h + 1 / 12) ≤ k * (h + 1 / 12) * β :=
      le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    calc _ ≤ k * (h + 1 / 12) - M * (k * (n - 1 / 12)) := sub_le_sub h1 h2
      _ ≤ k * (h + 1 / 12) * β - k * M * ((n - 1 / 4) * β) := by linarith
      _ = _ := by ring
  rw [hmean, hval] at hYle
  have hcost := hYle.trans hbound
  have hpart : Partial row adj Y := by
    have := Prescribed.mem_partials.1 (by_contra fun h ↦ hY0 (hμ.supp Y h))
    exact fun u hu v hv ↦ ⟨this.indep u hu v hv, this.inj u hu v hv⟩
  have hle : (#Y : ℝ) ≤ n := Nat.cast_le.mpr hpart.card_le
  have hcard : n ≤ #Y := by
    by_contra! hlt
    have h1 : (#Y : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ M)
    have h3 : (0 : ℝ) ≤ #(Y ∩ H) := Nat.cast_nonneg _
    linarith
  refine ⟨Y, hpart.full hcard, fun v hv ↦ hsupp ?_, ?_⟩
  · rw [← hmar v]
    exact (lt_of_le_of_ne (hμ.nonneg Y) hY0.symm).trans_le (single_le_sum
      (fun S _ ↦ hμ.nonneg S) (mem_filter.mpr ⟨mem_univ Y, hv⟩))
  · have h2 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ M)
    linarith

end ShortRows

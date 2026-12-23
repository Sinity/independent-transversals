module

public import AverageDegree.Cliques
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# The count under a condition on average degrees

There are `n` rows of `r` labels, and `G` is a graph on all labels. An independent transversal is
a choice of one label from each row with no edge between two chosen labels. Edges inside a row play
no role. The base `d exp (I(c))` is `4 d / e` for `c = 2`; `I(c)` is the integral of `log (c - x)`
over `0 ≤ x ≤ 1`. The maximum degree is not bounded in the hypotheses.
-/

namespace AverageDegree

/-- **Average degree.** Fix `c > 1` and `ε > 0`. If `r ≥ (c - δ) d`, the degrees in every row have
average at most `d`, and no label has more than `δ d` neighbours in one other row, then there are at
least `(d exp (I(c) - ε)) ^ n` independent transversals, where
`I(c) = c log c - (c - 1) log (c - 1) - 1`. Here `δ > 0` depends only on `c` and `ε`. -/
theorem average_degree_count (c ε : ℝ) (hc : 1 < c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n r : ℕ) (d : ℝ) (G : SimpleGraph (Fin n × Fin r)),
      0 < d → (c - δ) * d ≤ r →
      (∀ i, ∑ x, ({u | u.1 ≠ i ∧ G.Adj (i, x) u}.ncard : ℝ) ≤ d * r) →
      (∀ v j, j ≠ v.1 → ({y | G.Adj v (j, y)}.ncard : ℝ) ≤ δ * d) →
      (d * Real.exp (c * Real.log c - (c - 1) * Real.log (c - 1) - 1 - ε)) ^ n ≤
        {f : Fin n → Fin r | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)}.ncard := by
  classical
  obtain ⟨δ, hδ, h⟩ := average_degree hc hε
  refine ⟨δ, hδ, fun n r d G hd hr hsum hl => ?_⟩
  let H : SimpleGraph (Fin n × Fin r) :=
    { Adj := fun u v => u.1 ≠ v.1 ∧ G.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have key := h (Fin n) r d H hd hr (fun _ _ h => h.1) (fun v j => ?_) (fun i => ?_)
  · rw [Fintype.card_fin] at key
    refine key.trans (le_of_eq ?_)
    rw [count, ← Set.ncard_coe_finset]
    congr 2
    ext f
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact forall₂_congr fun i j => by simp [H]
  · by_cases hj : j = v.1
    · have : ldeg H v j = 0 := by simp [ldeg, H, hj]
      rw [this, Nat.cast_zero]; positivity
    · refine le_trans (le_of_eq ?_) (hl v j hj)
      rw [ldeg, ← Set.ncard_coe_finset]
      congr 2
      ext y
      simp [H, Ne.symm hj]
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hsum i)
    rw [deg, ← Set.ncard_coe_finset]
    congr 2
    ext u
    simp [H, ne_comm]

/-- **The base is best possible.** For all large `d` and `r = ⌈c d⌉` there are graphs with all
degrees equal to `d` and at most one neighbour in each row, for `n = k (d + 1)` rows and every `k`,
with at most `(d exp (I(c) + ε)) ^ n` independent transversals. -/
theorem average_degree_sharp (c ε : ℝ) (hc : 1 < c) (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ k : ℕ,
      ∃ G : SimpleGraph ((Fin k × Fin (d + 1)) × Fin ⌈c * d⌉₊),
        (∀ u v, G.Adj u v → u.1 ≠ v.1) ∧ (∀ v, {u | G.Adj v u}.ncard = d) ∧
        (∀ v j, {y | G.Adj v (j, y)}.ncard ≤ 1) ∧
        ({f : Fin k × Fin (d + 1) → Fin ⌈c * d⌉₊ |
            ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)}.ncard : ℝ) ≤
          (d * Real.exp (c * Real.log c - (c - 1) * Real.log (c - 1) - 1 + ε)) ^
            (k * (d + 1)) := by
  classical
  obtain ⟨d₀, h⟩ := cliques_upper hc hε
  refine ⟨d₀, fun d hd k => ⟨cliques k d ⌈c * d⌉₊,
    fun u v huv h => huv.2.1 (congrArg Prod.snd h), fun v => ?_, fun v j => ?_, ?_⟩⟩
  · refine Eq.trans ?_ (deg_cliques k d ⌈c * d⌉₊ v)
    rw [deg, ← Set.ncard_coe_finset]
    simp
  · refine le_trans (le_of_eq ?_) (ldeg_cliques_le k d ⌈c * d⌉₊ v j)
    rw [ldeg, ← Set.ncard_coe_finset]
    simp
  · refine le_trans (le_of_eq ?_) (h d hd k)
    rw [count, ← Set.ncard_coe_finset]
    congr 2
    ext f
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine forall₂_congr fun i j => ⟨fun h hij => h (fun he => hij.2.1 (congrArg Prod.snd he)) hij,
      fun h _ => h⟩

end AverageDegree

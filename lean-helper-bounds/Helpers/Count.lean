import Helpers.Start
import MoreTransversals.TiltMain

/-!
# The count with the released helper rules

The deadline start, the released rule with three helpers (`MoreTransversals.three_rule`) and the
released bounds with two helpers give the constant 5.182 for every closed family.
-/

namespace Helpers

open Finset Function
open ConstantTen (Closed)
open Potential (ind ind_nonneg sum_ind count_of_start)

theorem count_aux {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}
    (h : Closed G d F) (hF : F.Nonempty) (hn : 1 ≤ Fintype.card ι) :
    (d : ℝ) ^ Fintype.card ι ≤ 1 * (5.1816 ^ Fintype.card ι * #F) := by
  have hd := h.d_pos
  refine count_of_start h hn (t := 1 / 252) (c := 20629 / 10000)
    (M := 119614748 / 100000000 * (1 + meanZ / 252)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [meanZ]) (fun X s hs ↦ MoreTransversals.three_rule h X hs)
    (by norm_num) ?_ (by norm_num [meanZ])
  obtain ⟨X, hX, h1⟩ := start h hF ind_nonneg (by positivity : (0 : ℝ) ≤ d * (1 / 252))
  refine ⟨X, hX, h1.trans ?_⟩
  have e : (d * (1 / 252) * (meanZ / d) : ℝ) = meanZ / 252 := by field_simp
  rw [e, sum_ind, one_mul]
  have hz : 0 ≤ meanZ := by norm_num [meanZ]
  gcongr
  norm_num

open scoped Classical in
/-- **At least `(d / 5.182) ^ n` members in every closed family.** There are `n` rows of `2 * d`
labels, and every label has at most `d` neighbours. `F` is a nonempty family of independent
transversals in which a label without neighbours among the other chosen labels may always be
written into its row. -/
theorem closed_count {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (F : Finset (Fin n → Fin (2 * d))) (hF : F.Nonempty)
    (hind : ∀ f ∈ F, ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j))
    (hmove : ∀ f ∈ F, ∀ i a, (∀ j, j ≠ i → ¬ G.Adj (i, a) (j, f j)) → update f i a ∈ F) :
    ((d : ℝ) / 5.182) ^ n < #F := by
  have h1 := count_aux (Potential.closed_cross hd G hdeg F hind hmove) hF (by simpa using hn)
  rw [Fintype.card_fin, one_mul] at h1
  have hF' : (0 : ℝ) < #F := by exact_mod_cast hF.card_pos
  have h2 : (5.1816 : ℝ) ^ n < 5.182 ^ n :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  rw [div_pow, div_lt_iff₀ (by positivity), mul_comm]
  exact h1.trans_lt (by gcongr)

open scoped Classical in
/-- The bound 5.973 for closed families. -/
theorem closed_count_5973 {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (F : Finset (Fin n → Fin (2 * d))) (hF : F.Nonempty)
    (hind : ∀ f ∈ F, ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j))
    (hmove : ∀ f ∈ F, ∀ i a, (∀ j, j ≠ i → ¬ G.Adj (i, a) (j, f j)) → update f i a ∈ F) :
    ((d : ℝ) / 5.973) ^ n < #F := by
  refine lt_of_le_of_lt ?_ (closed_count hn hd G hdeg F hF hind hmove)
  gcongr
  norm_num

open scoped Classical in
/-- More than `(d / 5.182) ^ n` independent transversals. -/
theorem uniform_count {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) :
    ((d : ℝ) / 5.182) ^ n <
      #{f : Fin n → Fin (2 * d) | ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j)} := by
  refine closed_count hn hd G hdeg _ (Potential.nonempty_all hd G hdeg)
    (fun f hf ↦ (mem_filter.1 hf).2) fun f hf i a ha ↦ mem_filter.2 ⟨mem_univ _, fun j k hjk e ↦ ?_⟩
  have h1 := (mem_filter.1 hf).2
  by_cases hj : j = i
  · subst hj
    rw [update_self, update_of_ne hjk.symm] at e
    exact ha k hjk.symm e
  · rw [update_of_ne hj] at e
    by_cases hk : k = i
    · subst hk
      rw [update_self] at e
      exact ha j hj e.symm
    · rw [update_of_ne hk] at e
      exact h1 j k hjk e

end Helpers

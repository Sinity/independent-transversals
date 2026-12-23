module

public import AverageDegree.Rows
public import AverageDegree.Selection

/-!
# An equitable colouring of the rows

The rows can be coloured with `k` colours such that every label has almost the same number of
neighbours in the rows of each colour.
-/

namespace AverageDegree
open Finset Real Transversals.Batch
open scoped Classical
@[expose] public noncomputable section

variable {ι : Type} [Fintype ι] {t : ℕ}

private def colourWeight {k : ℕ} (G : SimpleGraph (ι × Fin t))
    (j : (ι × Fin t) × Fin k × Prop) (i : ι) (a : Fin k) : ℝ :=
  if (a = j.2.1) = j.2.2 then ldeg G j.1 i else 0

private theorem avg_colour_eq {k : ℕ} (a : Fin k) (x : ℝ) {s : Prop} (hs : s) :
    avg (fun b : Fin k => if (b = a) = s then x else 0) = x / k := by
  simp [avg, hs]

private theorem avg_colour_ne {k : ℕ} (a : Fin k) (x : ℝ) {s : Prop} (hs : ¬ s) :
    avg (fun b : Fin k => if (b = a) = s then x else 0) = x - x / k := by
  have hk : (k : ℝ) ≠ 0 := by have := a.pos; positivity
  have : ∀ b : Fin k, (if (b = a) = s then x else 0) = x - if b = a then x else 0 := by
    intro b; by_cases h : b = a <;> simp [h, hs]
  simp only [avg, this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `C` and `z` come from `exists_load_tilt`; `q` bounds the probability of one large deviation. -/
theorem exists_colouring {k : ℕ} (hk : 0 < k) {G : SimpleGraph (ι × Fin t)} {Δ : ℕ}
    (hΔ : ∀ v, deg G v ≤ Δ) {L D M η h z q : ℝ} (hL : 0 < L) (hl : ∀ v j, (ldeg G v j : ℝ) ≤ L)
    (hD : 0 ≤ D) (hM : (Δ : ℝ) ≤ M * D) (hM0 : 0 ≤ M) (hη : 0 ≤ η) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hh : (exp h - 1) * M ≤ η / 2)
    (hz : 0 ≤ z) (htune : (3 * M) * (exp z - 1 - z) ≤ η / 2 * z / 2)
    (hq : exp (-(η / 2 * z / 2) * D / L) ≤ q) (hq1 : q < 1)
    (hsum : q * (2 * k * (t * Δ)) ≤ h / 2) :
    ∃ c : ι → Fin k, ∀ v a,
      (degIn G {i | c i = a} v : ℝ) ≤ deg G v / k + η * D ∧
      deg G v / k - η * D ≤ (degIn G {i | c i = a} v : ℝ) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let w := colourWeight (k := k) G
  let mean : (ι × Fin t) × Fin k × Prop → ℝ := fun j => avg (load (w j))
  have hdeg (v) : (deg G v : ℝ) = ∑ i, (ldeg G v i : ℝ) := by rw [deg_eq_sum]; push_cast; rfl
  have mean_true (v a) : mean (v, a, True) = deg G v / k := by
    rw [hdeg, sum_div]
    exact (avg_load _).trans (sum_congr rfl fun i _ => avg_colour_eq a _ trivial)
  have mean_false (v a) : mean (v, a, False) = deg G v - deg G v / k := by
    rw [hdeg, sum_div, ← sum_sub_distrib]
    exact (avg_load _).trans (sum_congr rfl fun i _ => avg_colour_ne a _ not_false)
  have hdM (v) : (deg G v : ℝ) ≤ M * D := le_trans (by exact_mod_cast hΔ v) hM
  have hmean (j) : 0 ≤ mean j ∧ mean j ≤ M * D := by
    obtain ⟨v, a, s⟩ := j
    have h2 : (0 : ℝ) ≤ deg G v := Nat.cast_nonneg _
    have h3 : (deg G v : ℝ) / k ≤ deg G v := div_le_self h2 hk'
    have h4 : (0 : ℝ) ≤ deg G v / k := by positivity
    by_cases hs : s
    · rw [eq_true hs, mean_true]; exact ⟨h4, h3.trans (hdM v)⟩
    · rw [eq_false hs, mean_false]; exact ⟨by linarith, by linarith [hdM v]⟩
  have hsel := selection_loads h0 h1 w hL (by
      intro j i a
      simp only [w, colourWeight]
      split
      · exact ⟨Nat.cast_nonneg _, hl _ _⟩
      · exact ⟨le_rfl, hL.le⟩) hD hM0 hη hh hz htune hq hq1 (fun j => (hmean j).2) (by
      intro i
      refine le_trans (mul_le_mul_of_nonneg_left ?_ ((exp_pos _).le.trans hq)) hsum
      refine (Nat.cast_le.mpr (card_le_card (t := ({v | ldeg G v i ≠ 0} : Finset (ι × Fin t)) ×ˢ
        (univ : Finset (Fin k × Prop))) fun j hj => ?_)).trans ?_
      · obtain ⟨a, ha⟩ := of_mem_filter hj
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun h0 => ha ?_⟩, mem_univ _⟩
        simp [w, colourWeight, h0]
      · have hu : #(univ : Finset (Fin k × Prop)) = k * 2 := by simp
        rw [card_product, hu]
        refine (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (card_touching_le hΔ i))).trans_eq ?_
        push_cast; ring)
  have hpos : (0 : ℝ) < (Fintype.card (Fin k) * exp (-h)) ^ Fintype.card ι := by
    have : 0 < Fintype.card (Fin k) := Fintype.card_pos
    positivity
  obtain ⟨c, hc⟩ := card_pos.mp (Nat.cast_pos.mp (hpos.trans_le hsel))
  have hc := (mem_filter.mp hc).2
  refine ⟨c, fun v a => ?_⟩
  have key (s : Prop) : load (w (v, a, s)) c =
      ∑ i, if (c i = a) = s then (ldeg G v i : ℝ) else 0 := rfl
  have e1 : load (w (v, a, True)) c = degIn G {i | c i = a} v := by
    rw [key, degIn_eq_sum, sum_filter]; push_cast; simp
  have e2 : load (w (v, a, False)) c = deg G v - degIn G {i | c i = a} v := by
    rw [← e1, key, key, hdeg, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : c i = a <;> simp [h]
  have h2 := hc (v, a, True)
  have h3 := hc (v, a, False)
  change _ ≤ mean _ + _ at h2
  change _ ≤ mean _ + _ at h3
  rw [e1, mean_true] at h2
  rw [e2, mean_false] at h3
  exact ⟨h2, by linarith⟩

end
end AverageDegree

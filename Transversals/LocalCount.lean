module

public import Transversals.BatchCount
public import Transversals.SampleCount
public import Transversals.SampleMass

@[expose] public section

/-! The sharp count at sufficiently small relative local degree. -/
namespace Transversals.Sparse
open Finset Batch Sample OMA.S_independent_transversals_count_at_twice_maximum_degree
open scoped Classical
noncomputable section

private theorem restrict_bound {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : (ι → α) → Prop) (f : (ι → α) → ℝ) (b : ℝ) (hf : ∀ u, 0 ≤ f u)
    (hb : ∀ u, P u → b ≤ f u) : b * Sample.mass P ≤ avg f := by
  rw [Sample.mass_eq,Sample.prob,← avg_mul_left]
  refine avg_mono ?_
  intro u
  by_cases hu : P u
  · simpa only [ite_eq_left hu,mul_one] using hb u hu
  · simp only [ite_eq_right hu,mul_zero]
    exact hf u

theorem at_scale {n d D : ℕ} {L : ℝ} {G : SimpleGraph (V n d)}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (sz : Size D L) (hDL : (D:ℝ) ≤ L^2)
    (hG : Bounded G) (hl : Local G (L*d/(2*D))) :
    2*d^n ≤ transversalCount n d G := by
  have hmain := sample_mass hd sz hDL hG hl
  have hz := initial_rate hd sz.large hn
  have hgood (u : Draw n d D) (hu : Sample.Good G L univ u) :
      Real.exp (spread D 0 * n) ≤ (transversalCount n D (induced G u) : ℝ) := by
    obtain ⟨hb,hl'⟩ := good_full u hu
    exact batch_count sz.toScale hb hl'
  have ha := restrict_bound (Sample.Good G L (univ : State n D))
    (fun u => (transversalCount n D (induced G u) : ℝ)) _ (fun _ => Nat.cast_nonneg _) hgood
  rw [sample_count hd G] at ha
  have h := hz.trans ((mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le).trans ha)
  rw [mul_comm (((D:ℝ)/d)^n)] at h
  have hp : 0 < (D:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4096) sz.large
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  exact_mod_cast le_of_mul_le_mul_right h (by positivity : 0 < ((D:ℝ)/d)^n)

/-- A universal positive relative local-degree cutoff. The number of
rows and their common size are arbitrary. This is the exact right hand
side of the catalogue conjecture with an additional local hypothesis. -/
theorem sharp :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d →
      ∀ (G : SimpleGraph (V n d)), Bounded G → Local G (δ*d) →
        2*d^n ≤ transversalCount n d G := by
  obtain ⟨D,L,sz,hDL⟩ := exists_size
  have hp : 0 < (D:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4096) sz.large
  refine ⟨L/(2*D),div_pos sz.pos (by positivity),?_⟩
  intro n d hn hd G hg hl
  rw [div_mul_eq_mul_div] at hl
  by_cases h : 2 ≤ n
  · exact at_scale h hd sz hDL hg hl
  have he : n = 1 := by omega
  subst n
  simp [transversalCount]

end
end Transversals.Sparse

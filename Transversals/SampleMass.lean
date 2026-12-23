module

public import Transversals.SampleAlarm
public import Transversals.SampleControl
public import Transversals.SampleMeans
public import Transversals.SampleGood
public import Transversals.SampleRates

@[expose] public section

/-! Sampling a bounded-degree instance without a logarithmic loss. -/
namespace Transversals.Sparse.Sample
open Finset Transversals.Batch
open scoped Classical
noncomputable section
variable {n d D : ℕ} {L : ℝ} {G : SimpleGraph (V n d)}

private theorem fit (hd : 1 ≤ d) (sz : Size D L) (hDL : (D:ℝ) ≤ L^2)
    (hG : Bounded G) (hl : Local G (L*d/(2*D))) : loadsFit G D L := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0, by omega⟩⟩
  intro P hc a b v r
  have hw : ∀ i x, 0 ≤ probe G a b v r i x ∧ probe G a b v r i x ≤ 1 := by
    intro i x
    unfold probe
    split <;> simp
  have ht : 0 ≤ tilt := by unfold tilt gap K; positivity
  have hh := Control.load_tail hc (probe G a b v r) (show (0:ℝ) < 1 by norm_num)
    hw ht (bound D L r - 1)
  have hD : 1 ≤ D := le_trans (by decide : 1 ≤ 4096) sz.large
  have he := probe_rate sz hDL r (probe_mean hd hD hG hl a b v r)
  exact hh.trans (mul_le_mul_of_nonneg_right he (mass_nonneg P))

private theorem risk_symm (G : SimpleGraph (V n d)) (i j : V n D) :
    risk G i j = risk G j i := by
  unfold risk
  congr 1
  funext u
  exact propext (G.adj_comm _ _)

private theorem pair_bound [Nonempty (Fin (2*d))]
    (hf : loadsFit G D L) (S : State n D) (i j : V n D) (hi : i ∉ S)
    (hc : controlled (Good G L (S.erase j)) (toll D))
    (hm : mass (Good G L (S.erase j)) ≤ Real.exp (toll D) * mass (Good G L S)) :
    prob (fun u => Good G L S u ∧ (alarm G L i j u ∨ alarm G L j i u)) ≤
      (4 * (1/(D:ℝ)^4) * Real.exp (toll D) * mass (Good G L S)) * risk G i j := by
  let P := Good G L (S.erase j)
  have hp : ∀ u v : Draw n d D, (∀ k ∉ ({i,j} : State n D), u k = v k) → (P u ↔ P v) := by
    intro u v he
    refine good_supp _ _ _ ?_
    intro k hk
    apply he
    obtain ⟨hn,hs⟩ := mem_erase.mp hk
    simp [hn,show k ≠ i by rintro rfl; contradiction]
  have hp' : ∀ u v : Draw n d D, (∀ k ∉ ({j,i} : State n D), u k = v k) → (P u ↔ P v) := by
    simpa only [pair_comm j i] using hp
  have hb := alarm_bound hf P hc i j hp
  have hb' := alarm_bound hf P hc j i hp'
  rw [risk_symm G j i] at hb'
  refine le_trans (prob_union (Q := fun u => P u ∧ alarm G L i j u)
      (R := fun u => P u ∧ alarm G L j i u) ?_) ((add_le_add hb hb').trans ?_)
  · rintro u ⟨hu,hh⟩
    have hp0 : P u := good_mono _ _ (erase_subset _ _) u hu
    exact hh.imp (And.intro hp0) (And.intro hp0)
  · have hr : 0 ≤ risk G i j := prob_nonneg _
    have h0 := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 4 * (1/(D:ℝ)^4) * risk G i j by positivity)
    unfold P
    linarith only [h0]

theorem sample_mass (hd : 1 ≤ d) (sz : Size D L) (hDL : (D:ℝ) ≤ L^2)
    (hG : Bounded G) (hl : Local G (L*d/(2*D))) :
    Real.exp (-(toll D * Fintype.card (V n D))) ≤ mass (Good G L (univ : State n D)) := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0, by omega⟩⟩
  have hf := fit hd sz hDL hG hl
  refine hereditary (Good G L) (toll D) (by unfold toll; positivity)
    (by simp [Good]) good_mono good_supp ?_
  intro S i hi hc hm
  let M := mass (Good G L S)
  have hM : 0 ≤ M := mass_nonneg _
  let A := 4 * (1/(D:ℝ)^4) * Real.exp (toll D) * M
  have hA : 0 ≤ A := by unfold A; positivity
  let Bad (j : V n D) (u : Draw n d D) :=
    Good G L S u ∧ (alarm G L i j u ∨ alarm G L j i u)
  have hcover : prob (fun u => Good G L S u ∧ ¬Good G L (insert i S) u) ≤
      ∑ j ∈ S, prob (Bad j) := by
    apply prob_cover
    rintro u ⟨hu,hn⟩
    obtain ⟨j,hj,hb⟩ := good_alarm sz S i hi u hu hn
    exact ⟨j,hj,hu,hb⟩
  have hcst : ∑ j ∈ S, prob (Bad j) ≤ A * D := by
    have hh : ∑ j ∈ S, prob (Bad j) ≤ ∑ j ∈ S, A * risk G i j := by
      exact sum_le_sum fun j hj => pair_bound hf S i j hi (hc _ (erase_subset _ _)) (hm j hj)
    rw [← mul_sum] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
      (subset_univ S) (by intro j _ _; exact prob_nonneg _)).trans (risk_sum hd hG i)) hA)
  have hb : M ≤ mass (Good G L (insert i S)) + A * D := by
    unfold M
    rw [mass_eq, mass_eq]
    refine le_trans (prob_union (R := fun u => Good G L S u ∧ ¬Good G L (insert i S) u)
      (Q := Good G L (insert i S)) ?_) (add_le_add le_rfl (hcover.trans hcst))
    intro u hu
    exact or_iff_not_imp_left.mpr (fun hn => ⟨hu,hn⟩)
  have hwin := mul_le_mul_of_nonneg_right (toll_fits sz) hM
  change Real.exp (-toll D) * M ≤ _
  unfold A at hb
  linarith only [hwin,hb]

end
end Transversals.Sparse.Sample

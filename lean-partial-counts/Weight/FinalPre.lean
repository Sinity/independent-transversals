import Weight.FinalCells
import Weight.Transfer

/-! # The loss before the final interval -/

open Neutral
namespace Weight
open Final

theorem pre_loss {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
    {G : SimpleGraph (Σ i, L i)} {μ : (Σ i, L i) → ℝ}
    (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R) :
    LossOn G μ (1/2) (627973/1000000) (935844343/100000000000 * defect G μ) := by
  have : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have h0 : LossOn G μ (1/2) (569/1000) 0 := by
    refine ⟨by norm_num, le_rfl, ?_⟩
    intro x hx hx'
    rw [add_zero]
    exact ratio_middle hG ⟨by norm_num, by norm_num⟩ ⟨by linarith, hx'⟩ hx
  have h1 := h0.trans (LossOn.of_cell hG hn interval1 (c := 5669/100000) (by norm_num) (by norm_num))
  have h2 := h1.trans (LossOn.of_cell hG hn interval2 (c := 6823/100000) (by norm_num) (by norm_num))
  have h3 := h2.trans (LossOn.of_cell hG hn interval3 (c := 3967/50000) (by norm_num) (by norm_num))
  have h4 := h3.trans (LossOn.of_cell hG hn interval4 (c := 9041/100000) (by norm_num) (by norm_num))
  have h5 := h4.trans (LossOn.of_cell hG hn interval5 (c := 351/3125) (by norm_num) (by norm_num))
  have h6 := h5.trans (LossOn.of_cell hG hn interval6 (c := 859/6250) (by norm_num) (by norm_num))
  have h7 := h6.trans (LossOn.of_cell hG hn interval7 (c := 333/2000) (by norm_num) (by norm_num))
  have h8 := h7.trans (LossOn.of_cell hG hn interval8 (c := 20037/100000) (by norm_num) (by norm_num))
  have h9 := h8.trans (LossOn.of_cell hG hn interval9 (c := 11997/50000) (by norm_num) (by norm_num))
  have h10 := h9.trans (LossOn.of_cell hG hn interval10 (c := 28671/100000) (by norm_num) (by norm_num))
  have h11 := h10.trans (LossOn.of_cell hG hn interval11 (c := 17233/50000) (by norm_num) (by norm_num))
  have h12 := h11.trans (LossOn.of_cell hG hn interval12 (c := 41549/100000) (by norm_num) (by norm_num))
  have h13 := h12.trans (LossOn.of_cell hG hn interval13 (c := 6273/12500) (by norm_num) (by norm_num))
  have h14 := h13.trans (LossOn.of_cell hG hn interval14 (c := 60757/100000) (by norm_num) (by norm_num))
  have h15 := h14.trans (LossOn.of_cell hG hn interval15 (c := 73469/100000) (by norm_num) (by norm_num))
  convert h15 using 1
  ring

end Weight

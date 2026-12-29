import Weight.PairValues

/-! # The loss up to the join, including a cut in any interval -/

open Neutral
namespace Weight
open Pair

set_option maxHeartbeats 600000 in
theorem pair_loss {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
    {G : SimpleGraph (Σ i, L i)} {μ : (Σ i, L i) → ℝ}
    (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R) :
    LossOn G μ (1/2) (627973/1000000) (5897398153/1000000000000 * defect G μ) := by
  have : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have h0 : LossOn G μ (1/2) (569/1000) 0 := by
    refine ⟨by norm_num, le_rfl, ?_⟩
    intro x hx hx'
    rw [add_zero]
    exact ratio_middle hG ⟨by norm_num, by norm_num⟩ ⟨by linarith, hx'⟩ hx
  have h1 := h0.trans (of_cell hG hn box1 (c := 8761/500000) (by norm_num) (by norm_num))
  have h2 := h1.trans (of_cell hG hn box2 (c := 2083/100000) (by norm_num) (by norm_num))
  have h3 := h2.trans (of_cell hG hn box3 (c := 26681/1000000) (by norm_num) (by norm_num))
  have h4 := h3.trans (of_cell hG hn box4 (c := 32641/1000000) (by norm_num) (by norm_num))
  have h5 := h4.trans (of_cell hG hn box5 (c := 19343/500000) (by norm_num) (by norm_num))
  have h6 := h5.trans (of_cell hG hn box6 (c := 5641/125000) (by norm_num) (by norm_num))
  have h7 := h6.trans (of_cell hG hn box7 (c := 9617/200000) (by norm_num) (by norm_num))
  have h8 := h7.trans (of_cell hG hn box8 (c := 631/12500) (by norm_num) (by norm_num))
  have h9 := h8.trans (of_cell hG hn box9 (c := 58819/1000000) (by norm_num) (by norm_num))
  have h10 := h9.trans (of_cell hG hn box10 (c := 67837/1000000) (by norm_num) (by norm_num))
  have h11 := h10.trans (of_cell hG hn box11 (c := 19397/250000) (by norm_num) (by norm_num))
  have h12 := h11.trans (of_cell hG hn box12 (c := 88139/1000000) (by norm_num) (by norm_num))
  have h13 := h12.trans (of_cell hG hn box13 (c := 1991/20000) (by norm_num) (by norm_num))
  have h14 := h13.trans (of_cell hG hn box14 (c := 111899/1000000) (by norm_num) (by norm_num))
  have h15 := h14.trans (of_cell hG hn box15 (c := 125291/1000000) (by norm_num) (by norm_num))
  have h16 := h15.trans (of_cell hG hn box16 (c := 139793/1000000) (by norm_num) (by norm_num))
  have h17 := h16.trans (of_cell hG hn box17 (c := 155527/1000000) (by norm_num) (by norm_num))
  have h18 := h17.trans (of_cell hG hn box18 (c := 172609/1000000) (by norm_num) (by norm_num))
  have h19 := h18.trans (of_cell hG hn box19 (c := 191179/1000000) (by norm_num) (by norm_num))
  have h20 := h19.trans (of_cell hG hn box20 (c := 52847/250000) (by norm_num) (by norm_num))
  have h21 := h20.trans (of_cell hG hn box21 (c := 233419/1000000) (by norm_num) (by norm_num))
  have h22 := h21.trans (of_cell hG hn box22 (c := 128741/500000) (by norm_num) (by norm_num))
  have h23 := h22.trans (of_cell hG hn box23 (c := 4438/15625) (by norm_num) (by norm_num))
  have h24 := h23.trans (of_cell hG hn box24 (c := 156781/500000) (by norm_num) (by norm_num))
  have h25 := h24.trans (of_cell hG hn box25 (c := 86543/250000) (by norm_num) (by norm_num))
  have h26 := h25.trans (of_cell hG hn box26 (c := 382283/1000000) (by norm_num) (by norm_num))
  have h27 := h26.trans (of_cell hG hn box27 (c := 42231/100000) (by norm_num) (by norm_num))
  have h28 := h27.trans (of_cell hG hn box28 (c := 93409/200000) (by norm_num) (by norm_num))
  have h29 := h28.trans (of_cell hG hn box29 (c := 258281/500000) (by norm_num) (by norm_num))
  have h30 := h29.trans (of_cell hG hn box30 (c := 564457/1000000) (by norm_num) (by norm_num))
  convert h30 using 1
  ring

end Weight

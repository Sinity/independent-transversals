import Helpers.RootA

/-!
# Roots with one blocker
-/

namespace Helpers

open Finset Function
open ConstantTen (Closed bl mem_bl bl_eq_empty)
open MoreTransversals
open Potential

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {D : Finset ι} {X : ι → κ}
  {F : Finset (ι → κ)} {i j l m : ι} {a b c : κ} {u : ι × κ} {t g W : ℝ} {Q : (ι → κ) → ℝ}

/-- The loads that a first helper passes on. -/
def pass (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ) (X : ι → κ) (t : ℝ)
    (f : ι × κ → ℝ) (v : ι × κ) : ℝ :=
  up G d X (fun y ↦ c2 G X t y * f y + up G d X f y) v

theorem pass_nonneg (ht : 0 ≤ t) {f : ι × κ → ℝ} (hf : ∀ v, 0 ≤ f v) (v : ι × κ) :
    0 ≤ pass G d X t f v :=
  up_nonneg (fun y ↦ add_nonneg (mul_nonneg (by linarith [c2_ge (G := G) (X := X) ht y]) (hf y))
    (up_nonneg hf y)) v

/-- **The first helper.** -/
theorem child (B : Base G d F X Q t i g) (hi : i ∈ D) (hj : j ∉ D)
    (hu : bl G X (i, a) = {j}) (huc : ¬ G.Adj (i, a) (j, c))
    (hg : 0 ≤ g - fee Q d t X (i, a)) :
    (3 - bad G X (j, c) - 2 * hit G D X (j, c) - ∑ l ∈ bl G X (j, c), (L2 G d D X l +
      2 * nb G d (i, a) l + ∑ b, side G d X (i, a) j (l, b) / d)) * (g - fee Q d t X (i, a)) ≤
        c1 G X t (j, c) * fee Q d t X (j, c) + pass G d X t (fee Q d t X) (j, c) +
          (ev Q (fun τ ↦ chg (d * t) X τ (i, a) * bon (d * t) τ (j, c)) * (3 + 4 * t) +
            fee Q d t X (i, a) * (4 * t)) := by
  have h := B.closed
  have hd := h.d_pos
  have ht := B.t0
  have ht1 := B.t1
  have f0 := B.fee0
  have hij : j ≠ i := fun e ↦ hj (e ▸ hi)
  let A := acc d t X (fun τ ↦ chg (d * t) X τ (i, a)) (j, c)
  have cu (τ) : 0 ≤ chg (d * t) X τ (i, a) := chg_nonneg B.s0 _
  have hA0 (τ) : 0 ≤ A τ := acc_nonneg B.s0 cu _ τ
  have eA : ev Q A = fee Q d t X (i, a) +
    ev Q (fun τ ↦ chg (d * t) X τ (i, a) * bon (d * t) τ (j, c)) + fee Q d t X (j, c) := ev_acc _ _
  have b0 : 0 ≤ ev Q (fun τ ↦ chg (d * t) X τ (i, a) * bon (d * t) τ (j, c)) :=
    ev_nonneg B.Q0 fun τ ↦ mul_nonneg (cu τ) (bon_nonneg B.s0 _)
  set o := ev Q (fun τ ↦ chg (d * t) X τ (i, a) * bon (d * t) τ (j, c))
  have pas := pass_nonneg (G := G) (d := d) (X := X) ht f0 (j, c)
  have c10 := mul_le_mul_of_nonneg_right (c1_ge (G := G) (X := X) ht (j, c)) (f0 (j, c))
  have q1 := mul_nonneg b0 ht
  have q2 := mul_nonneg (f0 (i, a)) ht
  have q3 := mul_le_mul_of_nonneg_right (by linarith : 2 + 4 * t ≤ 3 - t) (f0 (j, c))
  have q4 := mul_nonneg (f0 (j, c)) ht
  have hS (l) : 0 ≤ L2 G d D X l + 2 * nb G d (i, a) l + ∑ b, side G d X (i, a) j (l, b) / d :=
    add_nonneg (add_nonneg (L2_nonneg l) (mul_nonneg zero_le_two (nb_nonneg _ _)))
      (sum_nonneg fun b _ ↦ div_nonneg (side_nonneg _ _ _) hd.le)
  have hS' := sum_nonneg fun l (_ : l ∈ bl G X (j, c)) ↦ hS l
  have hg1 := bad_nonneg (G := G) (X := X) (j, c)
  have hg2 := hit_nonneg (G := G) (D := D) (X := X) (j, c)
  have uX (k) (hk : k ≠ j) : ¬ G.Adj (i, a) (k, X k) := not_adj_of_bl hu.subset (by simpa using hk)
  set V := 3 - bad G X (j, c) - 2 * hit G D X (j, c) - ∑ l ∈ bl G X (j, c), (L2 G d D X l +
      2 * nb G d (i, a) l + ∑ b, side G d X (i, a) j (l, b) / d) with hV
  have none (hV0 : V ≤ 0) : V * (g - fee Q d t X (i, a)) ≤
        c1 G X t (j, c) * fee Q d t X (j, c) + pass G d X t (fee Q d t X) (j, c) +
          (o * (3 + 4 * t) + fee Q d t X (i, a) * (4 * t)) :=
    (mul_nonpos_of_nonpos_of_nonneg hV0 hg).trans (by nlinarith [f0 (j, c)])
  by_cases hw : bl G X (j, c) = ∅
  · have h1 := B.pay2 (a := a) (v := (j, c)) hij (put h (put h B.mem (bl_eq_empty.1 hw))
      (unblocked_update huc uX))
    have h2 := mul_le_mul_of_nonneg_right (by linarith : V ≤ 3) hg
    have e : c1 G X t (j, c) = 3 := by simp [c1, hw]
    rw [e]
    have : g ≤ ev Q A := h1
    linarith
  have hb1 := one_le_bad hw
  by_cases hwD : Disjoint (bl G X (j, c)) D
  swap
  · exact none (by rw [hV, hit_eq_one hwD]; linarith)
  -- it is enough to treat the gain that remains after this helper
  have rem (hV2 : V ≤ 2) (hV0 : 0 ≤ V) (hr : 0 ≤ g - ev Q A → V * (g - ev Q A) ≤
      ev Q A * (4 * t) + pass G d X t (fee Q d t X) (j, c)) : V * (g - fee Q d t X (i, a)) ≤
        c1 G X t (j, c) * fee Q d t X (j, c) + pass G d X t (fee Q d t X) (j, c) +
          (o * (3 + 4 * t) + fee Q d t X (i, a) * (4 * t)) := by
    have k1 := mul_le_mul_of_nonneg_right hV2 (add_nonneg b0 (f0 (j, c)))
    have k2 : V * (g - fee Q d t X (i, a)) = V * (g - ev Q A) + V * (o + fee Q d t X (j, c)) := by
      rw [eA]; ring
    have k3 : V * (g - ev Q A) ≤ ev Q A * (4 * t) + pass G d X t (fee Q d t X) (j, c) := by
      rcases le_total 0 (g - ev Q A) with hn | hn
      · exact hr hn
      · exact (mul_nonpos_of_nonneg_of_nonpos hV0 hn).trans
          (add_nonneg (mul_nonneg (ev_nonneg B.Q0 hA0) (by linarith)) pas)
    rw [eA] at k3
    rw [k2, eA]
    linarith
  rcases le_or_gt V 0 with hV0 | hV0
  · exact none hV0
  have hcard := card_pos.2 (ne_empty_iff_nonempty.1 hw)
  rcases (by omega : #(bl G X (j, c)) = 1 ∨ #(bl G X (j, c)) = 2 ∨ 3 ≤ #(bl G X (j, c))) with
    hc | hc | hc
  · obtain ⟨l, hl⟩ := card_eq_one.1 hc
    have hlD : l ∉ D := by
      rw [hl, disjoint_singleton_left] at hwD
      exact hwD
    refine rem (by linarith) hV0.le fun hn ↦ ?_
    have hbad : bad G X (j, c) = 1 := by simp [bad, hc]
    rw [hbad, hl, sum_singleton] at hV
    set n := nb G d (j, c) l with hnn
    have ht0 : 0 ≤ n := nb_nonneg _ _
    have hn1 : n ≤ 1 := nb_le_one h _ _
    have ha0 := nb_nonneg (G := G) (d := d) (i, a) l
    let S : Finset κ := {b | ¬ G.Adj (i, a) (l, b) ∧ ¬ G.Adj (j, c) (l, b)}
    let r : κ → ℝ := fun b ↦ bad G X (l, b) + hit G D X (l, b) + charge G X (L1 G d D X) (l, b)
    have hr (b) : 0 ≤ r b := add_nonneg (add_nonneg (bad_nonneg _) (hit_nonneg _))
      (charge_nonneg L1_nonneg _)
    have hB : 2 - nb G d (i, a) l - n ≤ (#S : ℝ) / d := clear_two h (i, a) (j, c) l
    have h2 : ∑ b ∈ S, (2 / (2 - n) - r b - side G d X (i, a) j (l, b)) / d =
        (#S : ℝ) / d * (2 / (2 - n)) - (∑ b ∈ S, r b / d +
          ∑ b ∈ S, side G d X (i, a) j (l, b) / d) := by
      simp only [sub_div, sum_sub_distrib, sum_const, nsmul_eq_mul]
      ring
    have h3 : ∑ b ∈ S, r b / d ≤ L2 G d D X l := by
      rw [L2, row, ite_eq_right hlD]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun b _ _ ↦ div_nonneg (hr b) hd.le
    have h4 : ∑ b ∈ S, side G d X (i, a) j (l, b) / d ≤ ∑ b, side G d X (i, a) j (l, b) / d :=
      sum_le_sum_of_subset_of_nonneg (subset_univ S) fun b _ _ ↦
        div_nonneg (side_nonneg _ _ _) hd.le
    have hω : 0 < 2 / (2 - n) := div_pos two_pos (by linarith)
    have hω2 : 2 / (2 - n) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h5 := mul_le_mul_of_nonneg_right hB hω.le
    have h6 : (2 - nb G d (i, a) l - n) * (2 / (2 - n)) = 2 - nb G d (i, a) l * (2 / (2 - n)) := by
      have : 2 - n ≠ 0 := by linarith
      field_simp
      ring
    have h7 := mul_le_mul_of_nonneg_left hω2 ha0
    have h8 : V ≤ ∑ b ∈ S, (2 / (2 - n) - r b - side G d X (i, a) j (l, b)) / d := by
      rw [h2]
      linarith
    let R (b : κ) : ℝ := ev Q (fun τ ↦ A τ * bon (d * t) τ (l, b)) * 2 + ev Q A * t +
          (c2 G X t (l, b) * fee Q d t X (l, b) + up G d X (fee Q d t X) (l, b))
    have R0 (b) : 0 ≤ R b := add_nonneg (add_nonneg (mul_nonneg (ev_nonneg B.Q0 fun τ ↦
      mul_nonneg (hA0 τ) (bon_nonneg B.s0 _)) zero_le_two) (mul_nonneg (ev_nonneg B.Q0 hA0) ht))
        (add_nonneg (mul_nonneg (by linarith [c2_ge (G := G) (X := X) ht (l, b)]) (f0 _))
          (up_nonneg f0 _))
    calc
      _ ≤ (∑ b ∈ S, (2 / (2 - n) - r b - side G d X (i, a) j (l, b)) / d) * (g - ev Q A) :=
        mul_le_mul_of_nonneg_right h8 hn
      _ = ∑ b ∈ S, (2 / (2 - n) - r b - side G d X (i, a) j (l, b)) * (g - ev Q A) / d := by
        rw [sum_mul]
        exact sum_congr rfl fun b _ ↦ by ring
      _ ≤ ∑ b ∈ S, R b / d := by
        refine sum_le_sum fun b hb ↦ div_le_div_of_nonneg_right ?_ hd.le
        simp only [S, mem_filter, mem_univ, true_and] at hb
        exact grand B hi hj hu huc hlD hl hb.1 hb.2 rfl hn
      _ ≤ ∑ b, R b / d := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun b _ _ ↦
        div_nonneg (R0 b) hd.le
      _ = _ := by
        simp only [R, add_div, sum_add_distrib, mul_div_right_comm _ (2 : ℝ), ← sum_mul]
        rw [sum_ev_bon hd, pass, up_one hl]
        have := sum_one h
        simp only [add_div, sum_add_distrib]
        have e : ∑ _b : κ, ev Q A * t / d = ev Q A * t * 2 := by
          rw [← this, mul_sum]
          exact sum_congr rfl fun _ _ ↦ by ring
        rw [e]
        ring
  · obtain ⟨l, m, hlm, hw2⟩ := card_eq_two.1 hc
    have hlD : l ∉ D := fun e ↦ disjoint_left.1 hwD (by simp [hw2]) e
    have hmD : m ∉ D := fun e ↦ disjoint_left.1 hwD (by simp [hw2]) e
    refine rem (by linarith) hV0.le fun hn ↦ ?_
    have hbad : bad G X (j, c) = 2 := by simp [bad, hc]
    refine fork B hi hj hu huc hlD hmD hlm hw2 rfl hn ?_
    rw [hbad, hw2, sum_pair hlm] at hV
    have h8 (l) : 0 ≤ ∑ b, side G d X (i, a) j (l, b) / d :=
      sum_nonneg fun b _ ↦ div_nonneg (side_nonneg _ _ _) hd.le
    linarith [h8 l, h8 m, nb_nonneg (G := G) (d := d) (i, a) l,
      nb_nonneg (G := G) (d := d) (i, a) m]
  · have : (3 : ℝ) ≤ bad G X (j, c) := by unfold bad; exact_mod_cast hc
    linarith

/-- The mass count of the released `root_one`. -/
theorem one_mass (h : Closed G d F) (hj : j ∉ D) :
    3 - L3 G d D X j ≤ ∑ c with ¬ G.Adj (i, a) (j, c),
      (3 - bad G X (j, c) - 2 * hit G D X (j, c) - ∑ l ∈ bl G X (j, c),
        (L2 G d D X l + 2 * nb G d (i, a) l + ∑ b, side G d X (i, a) j (l, b) / d)) / d := by
  have hd := h.d_pos
  let S : Finset κ := {c | ¬ G.Adj (i, a) (j, c)}
  change _ ≤ ∑ c ∈ S, _
  set s := nb G d (i, a) j with hs
  let f : ι → ℝ := fun l ↦ 2 * nb G d (i, a) l + ∑ b, side G d X (i, a) j (l, b) / d
  have hf (l) : 0 ≤ f l := add_nonneg (mul_nonneg zero_le_two (nb_nonneg _ _))
    (sum_nonneg fun b _ ↦ div_nonneg (side_nonneg _ _ _) hd.le)
  let r : κ → ℝ := fun c ↦ bad G X (j, c) + 2 * hit G D X (j, c) + charge G X (L2 G d D X) (j, c)
  have hr (c) : 0 ≤ r c := add_nonneg (add_nonneg (bad_nonneg _)
    (mul_nonneg zero_le_two (hit_nonneg _))) (charge_nonneg L2_nonneg _)
  have h3 : ∑ c ∈ S, (3 - bad G X (j, c) - 2 * hit G D X (j, c) - ∑ l ∈ bl G X (j, c),
      (L2 G d D X l + 2 * nb G d (i, a) l + ∑ b, side G d X (i, a) j (l, b) / d)) / d =
      3 * ((#S : ℝ) / d) - (∑ c ∈ S, r c / d + ∑ c ∈ S, (∑ l ∈ bl G X (j, c), f l) / d) := by
    rw [← sum_add_distrib, show 3 * ((#S : ℝ) / d) = ∑ c ∈ S, 3 / (d : ℝ) by
      rw [sum_const, nsmul_eq_mul]; ring, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    have : ∑ l ∈ bl G X (j, c), (L2 G d D X l + 2 * nb G d (i, a) l +
        ∑ b, side G d X (i, a) j (l, b) / d) =
          charge G X (L2 G d D X) (j, c) + ∑ l ∈ bl G X (j, c), f l := by
      rw [charge, ← sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ by simp only [f]; ring
    rw [this]
    simp only [r]
    ring
  have h4 : ∑ c ∈ S, r c / d ≤ L3 G d D X j := by
    rw [L3, row, ite_eq_right hj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun c _ _ ↦ div_nonneg (hr c) hd.le
  have ha1 : ∑ l ∈ univ.erase j, nb G d (i, a) l ≤ 1 - s := by
    rw [sum_erase_eq_sub (mem_univ j)]
    linarith [sum_nb_le h (i, a)]
  have h5 : ∑ c ∈ S, (∑ l ∈ bl G X (j, c), f l) / d ≤ 3 * (1 - s) := by
    calc
      _ ≤ ∑ c, (∑ l ∈ bl G X (j, c), f l) / d :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) fun c _ _ ↦
          div_nonneg (sum_nonneg fun l _ ↦ hf l) hd.le
      _ = ∑ l, f l * nb G d (l, X l) j := sum_blockers f j
      _ = ∑ l ∈ univ.erase j, f l * nb G d (l, X l) j := by
        rw [← add_sum_erase univ _ (mem_univ j), nb_self h (j, X j), mul_zero, zero_add]
      _ ≤ ∑ l ∈ univ.erase j, f l := sum_le_sum fun l _ ↦
        mul_le_of_le_one_right (hf l) (nb_le_one h _ _)
      _ = 2 * ∑ l ∈ univ.erase j, nb G d (i, a) l +
          ∑ l ∈ univ.erase j, ∑ b, side G d X (i, a) j (l, b) / d := by
        rw [sum_add_distrib, mul_sum]
      _ ≤ 2 * (1 - s) + (1 - s) := by
        refine add_le_add (by linarith) (le_trans ?_ ha1)
        calc
          _ ≤ ∑ l, ∑ b, side G d X (i, a) j (l, b) / d :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ ↦
              sum_nonneg fun b _ ↦ div_nonneg (side_nonneg _ _ _) hd.le
          _ = ∑ m, ∑ l, ∑ b, (if m ≠ j ∧ bl G X (l, b) = {m} then nb G d (i, a) m else 0) / d := by
            simp only [side, sum_div]
            rw [sum_comm]
            simp only [sum_comm (s := (univ : Finset κ)) (t := (univ : Finset ι))]
            rw [sum_comm]
          _ = ∑ m ∈ univ.erase j, nb G d (i, a) m *
              ∑ l, ∑ b, (if bl G X (l, b) = {m} then (1 : ℝ) else 0) / d := by
            rw [← filter_ne', sum_filter]
            refine sum_congr rfl fun m _ ↦ ?_
            by_cases hm : m ≠ j
            · rw [ite_eq_left hm, mul_sum]
              refine sum_congr rfl fun l _ ↦ ?_
              rw [mul_sum]
              refine sum_congr rfl fun b _ ↦ ?_
              by_cases hb : bl G X (l, b) = {m}
              · rw [ite_eq_left ⟨hm, hb⟩, ite_eq_left hb]; ring
              · rw [ite_eq_right (fun e ↦ hb e.2), ite_eq_right hb]; ring
            · simp [hm]
          _ ≤ _ := sum_le_sum fun m _ ↦
            mul_le_of_le_one_right (nb_nonneg _ _) (sum_only_blocker h m)
      _ = _ := by ring
  have h6 : 2 - s ≤ (#S : ℝ) / d := by
    have := clear_two h (i, a) (j, X j) j
    rw [nb_self h (j, X j), sub_zero] at this
    refine this.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun c hc ↦ ?_))
      hd.le)
    simp only [S, mem_filter] at hc ⊢
    tauto
  rw [h3]
  linarith

/-- **One blocker.** -/
theorem root_b (B : Base G d F X Q t i g) (hi : i ∈ D) (hj : j ∉ D) (hu : bl G X (i, a) = {j})
    (hW : W ≤ 3 - L3 G d D X j) (hW0 : 0 ≤ W) :
    W * g ≤ tree G d X t (fee Q d t X) (i, a) := by
  have h := B.closed
  have hd := h.d_pos
  have ht := B.t0
  have ht1 := B.t1
  have f0 := B.fee0
  have hW3 : W ≤ 3 := by linarith [L3_nonneg (G := G) (d := d) (D := D) (X := X) j]
  rcases le_or_gt (g - fee Q d t X (i, a)) 0 with hg | hg
  · have := mul_le_mul hW3 (by linarith : g ≤ fee Q d t X (i, a)) B.g0 (by norm_num)
    linarith [tree_ge B (i, a), f0 (i, a)]
  let o (c : κ) := ev Q (fun τ ↦ chg (d * t) X τ (i, a) * bon (d * t) τ (j, c))
  let R (c : κ) : ℝ := c1 G X t (j, c) * fee Q d t X (j, c) + pass G d X t (fee Q d t X) (j, c) +
          (o c * (3 + 4 * t) + fee Q d t X (i, a) * (4 * t))
  have R0 (c) : 0 ≤ R c := by
    have o0 : 0 ≤ o c := ev_nonneg B.Q0 fun τ ↦
      mul_nonneg (chg_nonneg B.s0 _) (bon_nonneg B.s0 _)
    have := mul_nonneg o0 (by linarith : 0 ≤ 3 + 4 * t)
    have := mul_nonneg (f0 (i, a)) (by linarith : 0 ≤ 4 * t)
    have := mul_nonneg (by linarith [c1_ge (G := G) (X := X) ht (j, c)] : 0 ≤ c1 G X t (j, c))
      (f0 (j, c))
    have := pass_nonneg (G := G) (d := d) (X := X) ht f0 (j, c)
    simp only [R]
    linarith
  have h1 : W * (g - fee Q d t X (i, a)) ≤ ∑ c, R c / d := by
    refine (mul_le_mul_of_nonneg_right (hW.trans (one_mass (i := i) (a := a) h hj)) hg.le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum (g := fun c ↦ R c / d) fun c hc ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ ↦ div_nonneg (R0 c) hd.le)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (child B hi hj hu (mem_filter.1 hc).2 hg.le) hd.le
  have h2 : ∑ c, R c / d = up G d X (fun w ↦ c1 G X t w * fee Q d t X w +
      pass G d X t (fee Q d t X) w) (i, a) + fee Q d t X (i, a) * (t * (3 + 4 * t) + 8 * t) := by
    have e1 : ∑ c, o c / d = fee Q d t X (i, a) * t := sum_ev_bon hd _ j
    have e2 : ∑ c, o c * (3 + 4 * t) / d = fee Q d t X (i, a) * t * (3 + 4 * t) := by
      rw [← e1, sum_mul]
      exact sum_congr rfl fun _ _ ↦ by ring
    have e3 : ∑ _c : κ, fee Q d t X (i, a) * (4 * t) / d = fee Q d t X (i, a) * (4 * t) * 2 := by
      rw [← sum_one h, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [up_one hu]
    simp only [R, add_div, sum_add_distrib]
    rw [e2, e3]
    ring
  have h3 : tree G d X t (fee Q d t X) (i, a) = 4 * fee Q d t X (i, a) +
      up G d X (fun w ↦ c1 G X t w * fee Q d t X w + pass G d X t (fee Q d t X) w) (i, a) := by
    simp [tree, up3, pass, hu]
  have h4 := mul_le_mul_of_nonneg_right hW3 (f0 (i, a))
  have h5 := mul_le_mul_of_nonneg_left (by nlinarith : t * (3 + 4 * t) + 8 * t ≤ 1) (f0 (i, a))
  have h6 : W * g = W * fee Q d t X (i, a) + W * (g - fee Q d t X (i, a)) := by ring
  rw [h3, h6]
  linarith

end

end Helpers

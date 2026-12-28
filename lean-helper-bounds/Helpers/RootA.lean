import Helpers.RootC

/-!
# Free roots and roots with one blocker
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

/-- The charge after one more label. -/
def acc (d : ℕ) (t : ℝ) (X : ι → κ) (A : (ι → κ) → ℝ) (v : ι × κ) (τ : ι → κ) : ℝ :=
  A τ * fac (d * t) τ v + chg (d * t) X τ v

theorem ev_mul_right (c : ℝ) (φ : (ι → κ) → ℝ) : ev Q (fun τ ↦ φ τ * c) = ev Q φ * c := by
  rw [mul_comm, ← ev_mul]; simp only [mul_comm]

theorem ev_div (c : ℝ) (φ : (ι → κ) → ℝ) : ev Q (fun τ ↦ φ τ / c) = ev Q φ / c := by
  simp only [div_eq_mul_inv, ev_mul_right]

theorem acc_nonneg {A : (ι → κ) → ℝ} (hs : 0 ≤ d * t) (hA : ∀ τ, 0 ≤ A τ) (v : ι × κ)
    (τ : ι → κ) : 0 ≤ acc d t X A v τ :=
  add_nonneg (mul_nonneg (hA τ) (zero_le_one.trans (one_le_fac hs v))) (chg_nonneg hs v)

theorem ev_acc (A : (ι → κ) → ℝ) (v : ι × κ) : ev Q (acc d t X A v) =
    ev Q A + ev Q (fun τ ↦ A τ * bon (d * t) τ v) + fee Q d t X v := by
  simp only [fee, ← ev_add]
  congr 1
  funext τ
  simp only [acc, fac]
  ring

theorem Base.pay1 (B : Base G d F X Q t i g) (hY : update X i a ∈ F) :
    g ≤ fee Q d t X (i, a) := by
  have h1 := B.least _ hY
  simp only [agr_one (X := X) (i, a), ev_add] at h1
  unfold fee
  linarith

theorem Base.pay2 (B : Base G d F X Q t i g) {v : ι × κ} (hv : v.1 ≠ i)
    (hY : update (update X v.1 v.2) i a ∈ F) :
    g ≤ ev Q (acc d t X (fun τ ↦ chg (d * t) X τ (i, a)) v) := by
  have h1 := (B.least _ hY).trans (ev_mono B.Q0 fun τ ↦
    (agr_two (X := X) (τ := τ) B.s0 (i, a) v hv).trans_eq (show _ =
      low (d * t) X τ i + acc d t X (fun τ ↦ chg (d * t) X τ (i, a)) v τ by
        simp only [acc]; ring))
  rw [ev_add] at h1
  linarith

theorem Base.pay3 (B : Base G d F X Q t i g) {v w : ι × κ} (hv : v.1 ≠ i) (hw : w.1 ≠ i)
    (hvw : w.1 ≠ v.1) (hY : update (update (update X w.1 w.2) v.1 v.2) i a ∈ F) :
    g ≤ ev Q (acc d t X (acc d t X (fun τ ↦ chg (d * t) X τ (i, a)) v) w) := by
  have h1 := (B.least _ hY).trans (ev_mono B.Q0 fun τ ↦
    (agr_three (X := X) (τ := τ) B.s0 (i, a) v w hv hw hvw).trans_eq (show _ =
      low (d * t) X τ i + acc d t X (acc d t X (fun τ ↦ chg (d * t) X τ (i, a)) v) w τ by
        simp only [acc]; ring))
  rw [ev_add] at h1
  linarith

theorem Base.pay4 (B : Base G d F X Q t i g) {v w z : ι × κ} (hv : v.1 ≠ i) (hw : w.1 ≠ i)
    (hvw : w.1 ≠ v.1) (hz : z.1 ≠ i) (hzv : z.1 ≠ v.1) (hzw : z.1 ≠ w.1)
    (hY : update (update (update (update X z.1 z.2) w.1 w.2) v.1 v.2) i a ∈ F) :
    g ≤ ev Q (acc d t X (acc d t X (acc d t X (fun τ ↦ chg (d * t) X τ (i, a)) v) w) z) := by
  have h1 := (B.least _ hY).trans (ev_mono B.Q0 fun τ ↦
    (agr_four (X := X) (τ := τ) B.s0 (i, a) v w z hv hw hvw hz hzv hzw).trans_eq (show _ =
      low (d * t) X τ i +
        acc d t X (acc d t X (acc d t X (fun τ ↦ chg (d * t) X τ (i, a)) v) w) z τ by
          simp only [acc]; ring))
  rw [ev_add] at h1
  linarith

/-- The bonus terms of a row. -/
theorem sum_ev_bon (hd : (0 : ℝ) < d) (A : (ι → κ) → ℝ) (j : ι) :
    ∑ b, ev Q (fun τ ↦ A τ * bon (d * t) τ (j, b)) / d = ev Q A * t := by
  simp only [← ev_div, ← ev_sum, ← ev_mul_right, mul_div_assoc, ← mul_sum, sum_bon hd]

theorem c2_ge (ht : 0 ≤ t) (v : ι × κ) : 2 ≤ c2 G X t v := by
  unfold c2; split_ifs <;> linarith

theorem c1_ge (ht : 0 ≤ t) (v : ι × κ) : 3 - t ≤ c1 G X t v := by
  unfold c1; split_ifs <;> linarith

theorem tree_ge (B : Base G d F X Q t i g) (v : ι × κ) :
    4 * fee Q d t X v ≤ tree G d X t (fee Q d t X) v := by
  have f0 := B.fee0
  have h2 (v) := c2_ge (G := G) (X := X) B.t0 v
  have h1 (v) := c1_ge (G := G) (X := X) B.t0 v
  have ht := B.t1
  have a1 := up3_nonneg (G := G) (d := d) (X := X) (T := fun w ↦ 4 * fee Q d t X w)
    (fun w ↦ by linarith [f0 w]) v
  have a2 := up_nonneg (G := G) (d := d) (X := X) (T := fun w ↦ c1 G X t w * fee Q d t X w +
    up G d X (fun y ↦ c2 G X t y * fee Q d t X y + up G d X (fee Q d t X) y) w) (fun w ↦
      add_nonneg (mul_nonneg (by linarith [h1 w]) (f0 w)) (up_nonneg (fun y ↦
        add_nonneg (mul_nonneg (by linarith [h2 y]) (f0 y)) (up_nonneg f0 y)) w)) v
  unfold tree
  linarith

/-- **Free roots.** -/
theorem root_free (B : Base G d F X Q t i g) (hu : bl G X (i, a) = ∅) (hW : W ≤ 4) :
    W * g ≤ tree G d X t (fee Q d t X) (i, a) := by
  have h1 := B.pay1 (put B.closed B.mem (bl_eq_empty.1 hu))
  have h2 := mul_le_mul_of_nonneg_right hW B.g0
  linarith [tree_ge B (i, a)]

theorem up_one {T : ι × κ → ℝ} {v : ι × κ} (hv : bl G X v = {l}) :
    up G d X T v = ∑ b, T (l, b) / d := by
  simp [up, hv]

theorem up_two {T : ι × κ → ℝ} {v : ι × κ} (hlm : l ≠ m) (hv : bl G X v = {l, m}) :
    up G d X T v = ∑ b, T (l, b) / d + ∑ b, T (m, b) / d := by
  rw [up, hv, card_pair hlm, ite_eq_left le_rfl, sum_pair hlm]

/-- **The second helper.** -/
theorem grand (B : Base G d F X Q t i g) (hi : i ∈ D) (hj : j ∉ D)
    (hu : bl G X (i, a) = {j}) (huc : ¬ G.Adj (i, a) (j, c)) (hl : l ∉ D)
    (hw : bl G X (j, c) = {l}) (hub : ¬ G.Adj (i, a) (l, b)) (hwb : ¬ G.Adj (j, c) (l, b))
    {A : (ι → κ) → ℝ} (hA : A = acc d t X (fun τ ↦ chg (d * t) X τ (i, a)) (j, c))
    (hg : 0 ≤ g - ev Q A) :
    (2 / (2 - nb G d (j, c) l) - (bad G X (l, b) + hit G D X (l, b) +
      charge G X (L1 G d D X) (l, b)) - side G d X (i, a) j (l, b)) * (g - ev Q A) ≤
        ev Q (fun τ ↦ A τ * bon (d * t) τ (l, b)) * 2 + ev Q A * t +
          (c2 G X t (l, b) * fee Q d t X (l, b) + up G d X (fee Q d t X) (l, b)) := by
  have h := B.closed
  have hd := h.d_pos
  have ht := B.t0
  have f0 := B.fee0
  have hA0 (τ) : 0 ≤ A τ := by
    rw [hA]; exact acc_nonneg B.s0 (fun τ ↦ chg_nonneg B.s0 _) _ τ
  have eA := ev_nonneg B.Q0 hA0
  have hlj : l ≠ j := fun e ↦ h.self_notMem X (j, c) (by rw [hw, e]; exact mem_singleton_self j)
  have hij : j ≠ i := fun e ↦ hj (e ▸ hi)
  have hil : l ≠ i := fun e ↦ hl (e ▸ hi)
  have b0 : 0 ≤ ev Q (fun τ ↦ A τ * bon (d * t) τ (l, b)) :=
    ev_nonneg B.Q0 fun τ ↦ mul_nonneg (hA0 τ) (bon_nonneg B.s0 _)
  have c20 := c2_ge (G := G) (X := X) ht (l, b)
  have cf := mul_le_mul_of_nonneg_right c20 (f0 (l, b))
  have u0 := up_nonneg (G := G) (d := d) (X := X) f0 (l, b)
  have eAt := mul_nonneg eA ht
  have hg1 := bad_nonneg (G := G) (X := X) (l, b)
  have hg2 := hit_nonneg (G := G) (D := D) (X := X) (l, b)
  have hg3 := charge_nonneg (G := G) (X := X) (L1_nonneg (G := G) (d := d) (D := D) (X := X)) (l, b)
  have hg4 := side_nonneg (G := G) (d := d) (X := X) (i, a) j (l, b)
  have ht0 := nb_nonneg (G := G) (d := d) (j, c) l
  have ht1 := nb_le_one h (j, c) l
  set n := nb G d (j, c) l
  have hω : 2 / (2 - n) ≤ 1 + n := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have big (hg' : 2 ≤ bad G X (l, b) + hit G D X (l, b) + charge G X (L1 G d D X) (l, b)) :
      (2 / (2 - n) - (bad G X (l, b) + hit G D X (l, b) + charge G X (L1 G d D X) (l, b)) -
        side G d X (i, a) j (l, b)) * (g - ev Q A) ≤
          ev Q (fun τ ↦ A τ * bon (d * t) τ (l, b)) * 2 + ev Q A * t +
            (c2 G X t (l, b) * fee Q d t X (l, b) + up G d X (fee Q d t X) (l, b)) :=
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hg).trans (by linarith [f0 (l, b)])
  have one (hY : update (update X l b) j c ∈ F) :
      (2 / (2 - n) - (bad G X (l, b) + hit G D X (l, b) + charge G X (L1 G d D X) (l, b)) -
        side G d X (i, a) j (l, b)) * (g - ev Q A) ≤
          ev Q (fun τ ↦ A τ * bon (d * t) τ (l, b)) * 2 + ev Q A * t +
            (c2 G X t (l, b) * fee Q d t X (l, b) + up G d X (fee Q d t X) (l, b)) := by
    have h1 := B.pay3 (a := a) (v := (j, c)) (w := (l, b)) hij hil hlj (put h hY
      (unblocked_update huc fun k hk ↦ by
        by_cases e : k = l
        · subst e; simpa using hub
        · rw [update_of_ne e]
          exact not_adj_of_bl hu.subset (by simpa using hk)))
    rw [← hA, ev_acc] at h1
    have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 / (2 - n) - (bad G X (l, b) +
      hit G D X (l, b) + charge G X (L1 G d D X) (l, b)) - side G d X (i, a) j (l, b) ≤ 2) hg
    linarith
  have wfree {Z : ι → κ} (hZ : ∀ k, k ≠ l → k ≠ j → ¬ G.Adj (j, c) (k, Z k)) (k : ι) :
      ¬ G.Adj (j, c) (k, update Z l b k) := by
    refine unblocked_update hwb (fun k hk ↦ ?_) k
    by_cases e : k = j
    · exact fun a ↦ h.rows _ _ a (by simp [e])
    · exact hZ k hk e
  have wX (k) (hk : k ≠ l) : ¬ G.Adj (j, c) (k, X k) :=
    not_adj_of_bl hw.subset (by simpa using hk)
  by_cases hy : bl G X (l, b) = ∅
  · exact one (put h (put h B.mem (bl_eq_empty.1 hy)) (wfree fun k hk _ ↦ wX k hk))
  have hb1 := one_le_bad hy
  by_cases hyD : Disjoint (bl G X (l, b)) D
  swap
  · exact big (by rw [hit_eq_one hyD]; linarith)
  by_cases hc : #(bl G X (l, b)) = 1
  swap
  · have : 2 ≤ #(bl G X (l, b)) := by
      have := card_pos.2 (ne_empty_iff_nonempty.1 hy)
      omega
    have : (2 : ℝ) ≤ bad G X (l, b) := by unfold bad; exact_mod_cast this
    exact big (by linarith)
  obtain ⟨m, hm⟩ := card_eq_one.1 hc
  have hmD : m ∉ D := by
    rw [hm, disjoint_singleton_left] at hyD
    exact hyD
  have hml : m ≠ l := fun e ↦ h.self_notMem X (l, b) (by rw [hm, e]; exact mem_singleton_self l)
  have hcm : charge G X (L1 G d D X) (l, b) = L1 G d D X m := by simp [charge, hm]
  have yX (k) (hk : k ≠ m) : ¬ G.Adj (l, b) (k, X k) :=
    not_adj_of_bl hm.subset (by simpa using hk)
  by_cases hmj : m = j
  · subst hmj
    by_cases hL : 1 ≤ L1 G d D X m
    · exact big (by rw [hcm]; linarith)
    have h1 := free_two' (X := X) h hmD (l, b) (m, c)
    rw [show nb G d (m, c) m = 0 from nb_self h (m, c)] at h1
    have h2 := nb_le_one h (l, b) m
    have h3 : 0 < (#{e | bl G X (m, e) = ∅ ∧ ¬ G.Adj (l, b) (m, e) ∧ ¬ G.Adj (m, c) (m, e)} : ℝ) /
        d := by linarith [not_le.1 hL]
    have h4 : 0 < #{e | bl G X (m, e) = ∅ ∧ ¬ G.Adj (l, b) (m, e) ∧ ¬ G.Adj (m, c) (m, e)} := by
      by_contra h5
      rw [not_lt.1 h5 |> Nat.le_zero.1] at h3
      simp at h3
    obtain ⟨e, he⟩ := card_pos.1 h4
    simp only [mem_filter, mem_univ, true_and] at he
    have h5 := put h (put h B.mem (bl_eq_empty.1 he.1)) (j := l) (c := b)
      (unblocked_update he.2.1 fun k hk ↦ yX k hk)
    have h6 := put h h5 (j := m) (c := c) (wfree fun k hk hk' ↦ by
      rw [update_of_ne hk']; exact wX k hk)
    refine one ?_
    convert h6 using 1
    rw [update_comm hlj.symm, update_idem]
  -- a chain
  have hside : side G d X (i, a) j (l, b) = nb G d (i, a) m := side_eq hmj hm
  have h1 := free_three (X := X) h hmD (i, a) (j, c) (l, b)
  have h2 := nb_add_le h (j, c) hml
  have h3 := nb_le_one h (l, b) m
  have hmi : m ≠ i := fun e ↦ hmD (e ▸ hi)
  have hu0 := nb_nonneg (G := G) (d := d) (i, a) m
  have hL0 := L1_nonneg (G := G) (d := d) (D := D) (X := X) m
  set E : Finset κ := {e | bl G X (m, e) = ∅ ∧ ¬ G.Adj (i, a) (m, e) ∧ ¬ G.Adj (j, c) (m, e) ∧
    ¬ G.Adj (l, b) (m, e)} with hE
  have hbad : bad G X (l, b) = 1 := by simp [bad, hc]
  set w := 2 / (2 - n) - (bad G X (l, b) + hit G D X (l, b) + charge G X (L1 G d D X) (l, b)) -
    side G d X (i, a) j (l, b) with hwdef
  have w1 : w ≤ 1 := by rw [hwdef, hbad]; linarith
  have w2 : w ≤ (#E : ℝ) / d := by rw [hwdef, hbad, hcm, hside]; linarith
  rcases le_or_gt w 0 with w0 | w0
  · exact (mul_nonpos_of_nonpos_of_nonneg w0 hg).trans (by linarith [f0 (l, b)])
  let A' := acc d t X A (l, b)
  have hA' (τ) : 0 ≤ A' τ := acc_nonneg B.s0 hA0 _ τ
  have pay (e) (he : e ∈ E) : g - ev Q A' ≤
      ev Q (fun τ ↦ A' τ * bon (d * t) τ (m, e)) + fee Q d t X (m, e) := by
    simp only [hE, mem_filter, mem_univ, true_and] at he
    obtain ⟨he, hue, hwe, hye⟩ := he
    have hY := put h (put h (put h B.mem (bl_eq_empty.1 he)) (j := l) (c := b)
      (unblocked_update hye yX)) (j := j) (c := c) (wfree fun k hk _ ↦ by
        by_cases e1 : k = m
        · subst e1; simpa using hwe
        · rw [update_of_ne e1]; exact wX k hk)
    have h4 := B.pay4 (a := a) (v := (j, c)) (w := (l, b)) (z := (m, e)) hij hil hlj hmi hmj hml
      (put h hY (unblocked_update huc fun k hk ↦ by
        by_cases e1 : k = l
        · subst e1; simpa using hub
        rw [update_of_ne e1]
        by_cases e2 : k = m
        · subst e2; simpa using hue
        rw [update_of_ne e2]
        exact not_adj_of_bl hu.subset (by simpa using hk)))
    rw [← hA, ev_acc] at h4
    linarith
  have pos (e : κ) : 0 ≤ ev Q (fun τ ↦ A' τ * bon (d * t) τ (m, e)) + fee Q d t X (m, e) :=
    add_nonneg (ev_nonneg B.Q0 fun τ ↦ mul_nonneg (hA' τ) (bon_nonneg B.s0 _)) (f0 _)
  have tot : ∑ e, (ev Q (fun τ ↦ A' τ * bon (d * t) τ (m, e)) + fee Q d t X (m, e)) / d =
      ev Q A' * t + up G d X (fee Q d t X) (l, b) := by
    simp only [add_div, sum_add_distrib]
    rw [sum_ev_bon hd, up_one hm]
  have k1 : w * (g - ev Q A') ≤ ev Q A' * t + up G d X (fee Q d t X) (l, b) := by
    rw [← tot]
    rcases le_or_gt (g - ev Q A') 0 with hn | hn
    · exact (mul_nonpos_of_nonneg_of_nonpos w0.le hn).trans
        (sum_nonneg fun e _ ↦ div_nonneg (pos e) hd.le)
    · calc
        _ ≤ (#E : ℝ) / d * (g - ev Q A') := mul_le_mul_of_nonneg_right w2 hn.le
        _ = ∑ _e ∈ E, (g - ev Q A') / d := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ e ∈ E, (ev Q (fun τ ↦ A' τ * bon (d * t) τ (m, e)) + fee Q d t X (m, e)) / d :=
          sum_le_sum fun e he ↦ div_le_div_of_nonneg_right (pay e he) hd.le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ ↦
          div_nonneg (pos e) hd.le
  have e1 : ev Q A' = ev Q A + ev Q (fun τ ↦ A τ * bon (d * t) τ (l, b)) + fee Q d t X (l, b) :=
    ev_acc A (l, b)
  have e2 : c2 G X t (l, b) = 2 + t := by simp [c2, hy]
  have k2 : w * (ev Q A' - ev Q A) ≤ 1 * (ev Q A' - ev Q A) :=
    mul_le_mul_of_nonneg_right w1 (by linarith [f0 (l, b)])
  have k3 : w * (g - ev Q A) = w * (g - ev Q A') + w * (ev Q A' - ev Q A) := by ring
  rw [k3, e2]
  have t1 := B.t1
  have k4 := mul_le_mul_of_nonneg_left (by linarith : t ≤ 1) b0
  rw [e1] at k1 k2 ⊢
  nlinarith [f0 (l, b)]

/-- A sum over part of a row after removing the labels that fail a condition. -/
theorem card_drop' (hd : (0 : ℝ) < d) (S : Finset κ) (P R : κ → Prop) [DecidablePred P]
    [DecidablePred R] (h : ∀ b, ¬ P b → R b) :
    (#S : ℝ) / d ≤ (#{b ∈ S | P b} : ℝ) / d + ∑ b, 1 / (d : ℝ) * (if R b then 1 else 0) := by
  rw [← mul_sum, one_div_mul_eq_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  have e : (#S : ℝ) = #{b ∈ S | P b} + #{b ∈ S | ¬ P b} := by
    exact_mod_cast (card_filter_add_card_filter_not (s := S) P).symm
  have e2 : (∑ b, if R b then (1 : ℝ) else 0) = #{b | R b} := by simp
  rw [e, e2]
  gcongr
  intro b hb
  simp only [mem_filter, mem_univ, true_and] at hb ⊢
  exact h b hb.2

/-- **A helper with two blockers.** -/
theorem fork (B : Base G d F X Q t i g) (hi : i ∈ D) (hj : j ∉ D)
    (hu : bl G X (i, a) = {j}) (huc : ¬ G.Adj (i, a) (j, c)) (hl : l ∉ D) (hm : m ∉ D)
    (hlm : l ≠ m) (hw : bl G X (j, c) = {l, m})
    {A : (ι → κ) → ℝ} (hA : A = acc d t X (fun τ ↦ chg (d * t) X τ (i, a)) (j, c))
    (hg : 0 ≤ g - ev Q A)
    (hW : W ≤ 1 - (L2 G d D X l + nb G d (i, a) l) - (L2 G d D X m + nb G d (i, a) m)) :
    W * (g - ev Q A) ≤ ev Q A * (4 * t) +
      up G d X (fun y ↦ c2 G X t y * fee Q d t X y + up G d X (fee Q d t X) y) (j, c) := by
  have h := B.closed
  have hd := h.d_pos
  have ht := B.t0
  have ht1 := B.t1
  have f0 := B.fee0
  have hA0 (τ) : 0 ≤ A τ := by
    rw [hA]; exact acc_nonneg B.s0 (fun τ ↦ chg_nonneg B.s0 _) _ τ
  have eA := ev_nonneg B.Q0 hA0
  have hlj : l ≠ j := fun e ↦ h.self_notMem X (j, c) (by rw [hw, e]; simp)
  have hmj : m ≠ j := fun e ↦ h.self_notMem X (j, c) (by rw [hw, e]; simp)
  have hij : j ≠ i := fun e ↦ hj (e ▸ hi)
  have hil : l ≠ i := fun e ↦ hl (e ▸ hi)
  have him : m ≠ i := fun e ↦ hm (e ▸ hi)
  let S (l : ι) : Finset κ :=
    {b | bl G X (l, b) = ∅ ∧ ¬ G.Adj (i, a) (l, b) ∧ ¬ G.Adj (j, c) (l, b)}
  have hS1 (l : ι) (hl : l ∉ D) :
      2 - L2 G d D X l - nb G d (i, a) l - nb G d (j, c) l ≤ (#(S l) : ℝ) / d := by
    have := free_two' (X := X) h hl (i, a) (j, c)
    have := L1_le_L2 (G := G) (d := d) (D := D) (X := X) l
    linarith
  have hcard (T : Finset κ) : (#T : ℝ) / d ≤ 2 := by
    rw [div_le_iff₀ hd]
    have := card_le_univ T
    rw [h.size] at this
    exact_mod_cast this
  have hn := nb_add_le h (j, c) hlm
  let p (v : ι × κ) : ℝ := ev Q (fun τ ↦ A τ * bon (d * t) τ v) + fee Q d t X v
  have p0 (v) : 0 ≤ p v :=
    add_nonneg (ev_nonneg B.Q0 fun τ ↦ mul_nonneg (hA0 τ) (bon_nonneg B.s0 _)) (f0 _)
  let x (q : κ × κ) : ℝ := ev Q fun τ ↦
    (A τ * bon (d * t) τ (l, q.1) + chg (d * t) X τ (l, q.1)) * bon (d * t) τ (m, q.2)
  have x0 (q) : 0 ≤ x q := ev_nonneg B.Q0 fun τ ↦ mul_nonneg (add_nonneg
    (mul_nonneg (hA0 τ) (bon_nonneg B.s0 _)) (chg_nonneg B.s0 _)) (bon_nonneg B.s0 _)
  let T : Finset (κ × κ) := {q ∈ S l ×ˢ S m | ¬ G.Adj (l, q.1) (m, q.2)}
  have pay : ∀ q ∈ T, g - ev Q A ≤ p (l, q.1) + p (m, q.2) + x q := by
    intro q hq
    simp only [T, S, mem_filter, mem_product, mem_univ, true_and] at hq
    obtain ⟨⟨⟨p1, p2, p3⟩, q1, q2, q3⟩, hpq⟩ := hq
    have hY := put h (put h (put h B.mem (bl_eq_empty.1 q1)) (j := l) (c := q.1)
      (unblocked_update hpq fun k _ ↦ bl_eq_empty.1 p1 k)) (j := j) (c := c)
      (unblocked_update p3 fun k hk ↦ by
        by_cases e : k = m
        · subst e; simpa using q3
        · rw [update_of_ne e]
          exact not_adj_of_bl hw.subset (by simp [e, hk]))
    have h4 := B.pay4 (a := a) (v := (j, c)) (w := (l, q.1)) (z := (m, q.2)) hij hil hlj him hmj
      hlm.symm (put h hY (unblocked_update huc fun k hk ↦ by
        by_cases e1 : k = l
        · subst e1; simpa using p2
        rw [update_of_ne e1]
        by_cases e2 : k = m
        · subst e2; simpa using q2
        rw [update_of_ne e2]
        exact not_adj_of_bl hu.subset (by simpa using hk)))
    refine le_trans (sub_le_sub_right h4 _) (le_of_eq ?_)
    rw [← hA, sub_eq_iff_eq_add]
    simp only [p, x, fee, ← ev_add]
    congr 1
    funext τ
    simp only [acc, fac]
    ring
  set g' := g - ev Q A with hg'
  have a1 : Avg g' (fun θ ↦ ∑ b, 1 / (d : ℝ) * (if 0 < θ ∧ θ ≤ p (l, b) then 1 else 0))
      (∑ b, 1 / (d : ℝ) * p (l, b)) :=
    Avg.sum _ fun b _ ↦ (Avg.ind (p0 _) (by linarith)).mul (by positivity)
  have a2 : Avg g' (fun θ ↦ ∑ b, 1 / (d : ℝ) * (if g' - p (m, b) < θ ∧ θ ≤ g' then 1 else 0))
      (∑ b, 1 / (d : ℝ) * p (m, b)) :=
    Avg.sum _ fun b _ ↦ (Avg.ind (p0 _) (by linarith)).mul (by positivity)
  have a3 : Avg g' (fun θ ↦ ∑ q ∈ T, 2 / (d : ℝ) ^ 2 *
      (if p (l, q.1) < θ ∧ θ ≤ g' - p (m, q.2) then 1 else 0)) (∑ q ∈ T, 2 / (d : ℝ) ^ 2 * x q) :=
    Avg.sum _ fun q hq ↦ (Avg.ind (x0 q) (by linarith [pay q hq])).mul (by positivity)
  have key := ((a1.add a2).add a3).le (W := W) hg fun θ h0 h1 ↦ by
    let S1 : Finset κ := {b ∈ S l | p (l, b) < θ}
    let S2 : Finset κ := {b ∈ S m | θ ≤ g' - p (m, b)}
    have d1 := card_drop' hd (S l) (fun b ↦ p (l, b) < θ) (fun b ↦ 0 < θ ∧ θ ≤ p (l, b))
      fun b hb ↦ ⟨h0, not_lt.1 hb⟩
    have d2 := card_drop' hd (S m) (fun b ↦ θ ≤ g' - p (m, b)) (fun b ↦ g' - p (m, b) < θ ∧ θ ≤ g')
      fun b hb ↦ ⟨not_le.1 hb, h1⟩
    have hp1 := pairs_ge h S1 S2 l m
    have hp2 := pairs_ge h S2 S1 m l
    rw [← card_swap] at hp2
    have hP := pair_mass (p := (#S1 : ℝ) / d + #S2 / d - 2) (hcard S1) (hcard S2) (by positivity)
      le_rfl hp1 hp2
    have d3 : (2 : ℝ) * ((#{q ∈ S1 ×ˢ S2 | ¬ G.Adj (l, q.1) (m, q.2)} : ℝ) / d ^ 2) ≤
        ∑ q ∈ T, 2 / (d : ℝ) ^ 2 *
          (if p (l, q.1) < θ ∧ θ ≤ g' - p (m, q.2) then 1 else 0) := by
      rw [← mul_sum, show ∀ y : ℝ, 2 * (y / (d : ℝ) ^ 2) = 2 / (d : ℝ) ^ 2 * y by intro y; ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      refine Nat.cast_le.2 (card_le_card fun q hq ↦ ?_)
      simp only [T, S1, S2, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, hq.2⟩, hq.1.1.2, hq.1.2.2⟩
    have := hS1 l hl
    have := hS1 m hm
    simp only [S1, S2] at *
    linarith
  have hx : ∑ q ∈ T, 2 / (d : ℝ) ^ 2 * x q ≤
      ev Q A * (2 * t ^ 2) + (∑ b, fee Q d t X (l, b) / d) * (2 * t) := by
    have e2 : ∑ q, 2 / (d : ℝ) ^ 2 * x q =
        ev Q A * (2 * t ^ 2) + (∑ b, fee Q d t X (l, b) / d) * (2 * t) := by
      have e3 : (fun τ ↦ ∑ b, ∑ e, 2 / (d : ℝ) ^ 2 * ((A τ * bon (d * t) τ (l, b) +
          chg (d * t) X τ (l, b)) * bon (d * t) τ (m, e))) = fun τ ↦
            A τ * (2 * t ^ 2) + (∑ b, chg (d * t) X τ (l, b) / d) * (2 * t) := by
        funext τ
        have o (k : ι) := sum_bon (t := t) hd τ k
        have e4 (b e) : 2 / (d : ℝ) ^ 2 * ((A τ * bon (d * t) τ (l, b) +
          chg (d * t) X τ (l, b)) * bon (d * t) τ (m, e)) = (2 * (A τ * (bon (d * t) τ (l, b) / d) +
            chg (d * t) X τ (l, b) / d)) * (bon (d * t) τ (m, e) / d) := by ring
        simp only [e4]
        rw [← sum_mul_sum, o, ← mul_sum, sum_add_distrib, ← mul_sum, o]
        ring
      have e5 := congrArg (ev Q) e3
      simp only [ev_sum, ev_mul, ev_add, ev_mul_right, ev_div] at e5
      rw [Fintype.sum_prod_type]
      exact e5
    rw [← e2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ ↦
      mul_nonneg (by positivity) (x0 q)
  have eR (k) : ∑ b, 1 / (d : ℝ) * p (k, b) = ev Q A * t + ∑ b, fee Q d t X (k, b) / d := by
    rw [← sum_ev_bon hd A k, ← sum_add_distrib]
    exact sum_congr rfl fun b _ ↦ by simp only [p]; ring
  rw [eR, eR] at key
  have low (k) : 2 * ∑ b, fee Q d t X (k, b) / d ≤
      ∑ b, (c2 G X t (k, b) * fee Q d t X (k, b) + up G d X (fee Q d t X) (k, b)) / d := by
    rw [mul_sum]
    refine sum_le_sum fun b _ ↦ ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hd.le
    linarith [mul_le_mul_of_nonneg_right (c2_ge (G := G) (X := X) ht (k, b)) (f0 (k, b)),
      up_nonneg (G := G) (d := d) (X := X) f0 (k, b)]
  rw [up_two hlm hw]
  have R0 (k) : 0 ≤ ∑ b, fee Q d t X (k, b) / d := sum_nonneg fun b _ ↦ div_nonneg (f0 _) hd.le
  have k1 := low l
  have k2 := low m
  have k3 := mul_le_mul_of_nonneg_left (by linarith : 2 * t ≤ 1) (R0 l)
  have k4 := mul_le_mul_of_nonneg_left (by nlinarith : 2 * t ^ 2 ≤ 2 * t) eA
  linarith [R0 l, R0 m]

end

end Helpers

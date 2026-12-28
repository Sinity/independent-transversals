import Helpers.Tree

/-!
# Roots with three blockers

A threshold is a price. Labels above the threshold are removed; among the others `triples_ge`
finds triples, and each of them can only be too cheap by its cross terms.
-/

namespace Helpers

open Finset Function
open ConstantTen (Closed bl mem_bl bl_eq_empty)
open MoreTransversals
open Potential

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {D : Finset ι} {X : ι → κ}
  {F : Finset (ι → κ)} {i j l m : ι} {a : κ} {u : ι × κ} {t g W : ℝ} {Q : (ι → κ) → ℝ}

/-- The mean charge of a label. -/
def fee (Q : (ι → κ) → ℝ) (d : ℕ) (t : ℝ) (X : ι → κ) (v : ι × κ) : ℝ :=
  ev Q fun τ ↦ chg (d * t) X τ v

/-- The setting: a member with least potential, normalised, and the gain of the row `i`. -/
structure Base (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (d : ℕ) (F : Finset (ι → κ))
    (X : ι → κ) (Q : (ι → κ) → ℝ) (t : ℝ) (i : ι) (g : ℝ) : Prop where
  closed : Closed G d F
  mem : X ∈ F
  Q0 : ∀ τ, 0 ≤ Q τ
  t0 : 0 ≤ t
  t1 : t ≤ 3 / 50
  g0 : 0 ≤ g
  least : ∀ Y ∈ F, g + ev Q (fun τ ↦ low (d * t) X τ i) ≤ ev Q fun τ ↦ agr (d * t) univ Y τ

theorem Base.s0 (B : Base G d F X Q t i g) : 0 ≤ d * t := mul_nonneg (Nat.cast_nonneg _) B.t0

theorem Base.fee0 (B : Base G d F X Q t i g) (v : ι × κ) : 0 ≤ fee Q d t X v :=
  ev_nonneg B.Q0 fun _ ↦ chg_nonneg B.s0 v

/-- A sum over part of a row after removing the labels at or above the threshold. -/
theorem card_drop (hd : (0 : ℝ) < d) (S : Finset κ) (p : κ → ℝ) (θ : ℝ) (h0 : 0 < θ) :
    (#S : ℝ) / d ≤ (#{b ∈ S | p b < θ} : ℝ) / d +
      ∑ b, 1 / (d : ℝ) * (if 0 < θ ∧ θ ≤ p b then 1 else 0) := by
  rw [← mul_sum, one_div_mul_eq_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  have e : (#S : ℝ) = #{b ∈ S | p b < θ} + #{b ∈ S | ¬ p b < θ} := by
    exact_mod_cast (card_filter_add_card_filter_not (s := S) fun b ↦ p b < θ).symm
  have e2 : (∑ b, if 0 < θ ∧ θ ≤ p b then (1 : ℝ) else 0) = #{b | 0 < θ ∧ θ ≤ p b} := by simp
  rw [e, e2]
  gcongr
  intro b hb
  simp only [mem_filter, mem_univ, true_and, not_lt] at hb ⊢
  exact ⟨h0, hb.2⟩

theorem tri (c : ℝ) (A B C : κ → ℝ) :
    ∑ p, ∑ q, ∑ r, c * (A p * B q * C r) = c * ((∑ p, A p) * (∑ q, B q) * ∑ r, C r) := by
  simp only [← mul_sum, ← sum_mul]

/-- The cross terms of three labels. -/
def cross3 (s : ℝ) (X τ : ι → κ) (u v w z : ι × κ) : ℝ :=
  chg s X τ u * (fac s τ v * (fac s τ w * fac s τ z) - 1) +
    chg s X τ v * (fac s τ w * fac s τ z - 1) + chg s X τ w * (fac s τ z - 1)

theorem cross3_nonneg {s : ℝ} (hs : 0 ≤ s) (τ : ι → κ) (u v w z : ι × κ) :
    0 ≤ cross3 s X τ u v w z := by
  have h1 := one_le_fac (τ := τ) hs v
  have h2 := one_le_fac (τ := τ) hs w
  have h3 := one_le_fac (τ := τ) hs z
  have h4 : 1 ≤ fac s τ w * fac s τ z := one_le_mul_of_one_le_of_one_le h2 h3
  have h5 : 1 ≤ fac s τ v * (fac s τ w * fac s τ z) := one_le_mul_of_one_le_of_one_le h1 h4
  unfold cross3
  have := chg_nonneg (X := X) (τ := τ) hs u
  have := chg_nonneg (X := X) (τ := τ) hs v
  have := chg_nonneg (X := X) (τ := τ) hs w
  have := mul_nonneg ‹0 ≤ chg s X τ u› (by linarith : 0 ≤ fac s τ v * (fac s τ w * fac s τ z) - 1)
  have := mul_nonneg ‹0 ≤ chg s X τ v› (by linarith : 0 ≤ fac s τ w * fac s τ z - 1)
  have := mul_nonneg ‹0 ≤ chg s X τ w› (by linarith : 0 ≤ fac s τ z - 1)
  linarith

/-- The sum of the cross terms over three rows. -/
theorem sum_cross3 (h : Closed G d F) (τ : ι → κ) (u : ι × κ) (j l m : ι) :
    ∑ p, ∑ q, ∑ r, 2 / (d : ℝ) ^ 3 * cross3 (d * t) X τ u (m, r) (l, q) (j, p) =
      chg (d * t) X τ u * (2 * ((2 + t) ^ 3 - 8)) +
        (∑ r, chg (d * t) X τ (m, r) / d) * (2 * ((2 + t) ^ 2 - 4)) +
          (∑ q, chg (d * t) X τ (l, q) / d) * (4 * t) := by
  have f1 (k : ι) := sum_fac (t := t) h τ k
  have e1 := sum_one h
  let A (k : ι) (b : κ) : ℝ := fac (d * t) τ (k, b) / d
  let C (k : ι) (b : κ) : ℝ := chg (d * t) X τ (k, b) / d
  let O (_ : κ) : ℝ := 1 / d
  have e (p q r) : 2 / (d : ℝ) ^ 3 * cross3 (d * t) X τ u (m, r) (l, q) (j, p) =
      2 * chg (d * t) X τ u * (A j p * A l q * A m r) - 2 * chg (d * t) X τ u * (O p * O q * O r) +
        2 * (A j p * A l q * C m r) - 2 * (O p * O q * C m r) +
          2 * (A j p * C l q * O r) - 2 * (O p * C l q * O r) := by
    simp only [cross3, A, C, O]
    ring
  simp only [e, sum_add_distrib, sum_sub_distrib, tri]
  simp only [A, C, O, f1, e1]
  ring

/-- **Three blockers.** -/
theorem root_c (B : Base G d F X Q t i g) (hi : i ∈ D) (hj : j ∉ D) (hl : l ∉ D) (hm : m ∉ D)
    (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m) (hu : bl G X (i, a) = {j, l, m})
    (hW : W ≤ 1 - L3 G d D X j - L3 G d D X l - L3 G d D X m) (hW0 : 0 ≤ W) :
    W * g ≤ tree G d X t (fee Q d t X) (i, a) := by
  have h := B.closed
  have hd := h.d_pos
  have hs := B.s0
  have ht := B.t0
  have ht1 := B.t1
  have f0 := B.fee0
  have hij : j ≠ i := fun e ↦ hj (e ▸ hi)
  have hil : l ≠ i := fun e ↦ hl (e ▸ hi)
  have him : m ≠ i := fun e ↦ hm (e ▸ hi)
  have hW1 : W ≤ 1 := by
    linarith [L3_nonneg (G := G) (d := d) (D := D) (X := X) j,
      L3_nonneg (G := G) (d := d) (D := D) (X := X) l,
      L3_nonneg (G := G) (d := d) (D := D) (X := X) m]
  set f := fee Q d t X with hf
  let R (k : ι) : ℝ := ∑ b, f (k, b) / d
  have R0 (k) : 0 ≤ R k := sum_nonneg fun b _ ↦ div_nonneg (f0 _) hd.le
  have hc : #(bl G X (i, a)) = 3 := by
    rw [hu, card_insert_of_notMem (by simp [hjl, hjm]), card_pair hlm]
  have goal : tree G d X t f (i, a) = 4 * f (i, a) + 4 * (R j + R l + R m) := by
    simp only [tree, up, up3, hc]
    rw [ite_eq_left trivial, ite_eq_right (by norm_num), hu, sum_insert (by simp [hjl, hjm]),
      sum_pair hlm]
    simp only [R, mul_div_assoc, ← mul_sum]
    ring
  rw [goal]
  rcases le_or_gt (g - f (i, a)) 0 with hg | hg
  · have := mul_le_mul hW1 (by linarith : g ≤ f (i, a)) B.g0 zero_le_one
    linarith [R0 j, R0 l, R0 m, f0 (i, a)]
  let S (j : ι) : Finset κ := {c | bl G X (j, c) = ∅ ∧ ¬ G.Adj (i, a) (j, c)}
  have hS (j : ι) (hj : j ∉ D) : 2 - L3 G d D X j - nb G d (i, a) j ≤ (#(S j) : ℝ) / d := by
    have h1 := free_two' (X := X) h hj (i, a) (j, X j)
    rw [nb_self h (j, X j)] at h1
    have h2 : (#{c | bl G X (j, c) = ∅ ∧ ¬ G.Adj (i, a) (j, c) ∧ ¬ G.Adj (j, X j) (j, c)} : ℝ) / d ≤
        (#(S j) : ℝ) / d := by
      refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun c hc ↦ ?_)) hd.le
      simp only [S, mem_filter] at hc ⊢
      tauto
    linarith [L1_le_L2 (G := G) (d := d) (D := D) (X := X) j,
      L2_le_L3 (G := G) (d := d) (D := D) (X := X) j]
  have hn : nb G d (i, a) j + nb G d (i, a) l + nb G d (i, a) m ≤ 1 := by
    refine le_trans (le_of_eq ?_) ((sum_le_sum_of_subset_of_nonneg (subset_univ {j, l, m})
      fun k _ _ ↦ nb_nonneg _ _).trans (sum_nb_le h (i, a)))
    rw [sum_insert (by simp [hjl, hjm]), sum_pair hlm, add_assoc]
  let T : Finset (κ × κ × κ) := triples h (S j) (S l) (S m) j l m
  let x (p : κ × κ × κ) : ℝ :=
    ev Q fun τ ↦ cross3 (d * t) X τ (i, a) (m, p.2.2) (l, p.2.1) (j, p.1)
  have x0 (p) : 0 ≤ x p := ev_nonneg B.Q0 fun τ ↦ cross3_nonneg hs τ _ _ _ _
  -- every triple pays for the gain
  have pay : ∀ p ∈ T, g ≤ f (i, a) + f (j, p.1) + f (l, p.2.1) + f (m, p.2.2) + x p := by
    intro p hp
    simp only [T, triples, S, mem_filter, mem_univ, true_and] at hp
    obtain ⟨⟨⟨p1, p2⟩, ⟨q1, q2⟩, r1, r2⟩, hpq, hpr, hqr⟩ := hp
    have hY1 := put h B.mem (bl_eq_empty.1 p1)
    have hY2 := put h hY1 (j := l) (c := p.2.1)
      (unblocked_update (fun e ↦ hpq e.symm) fun k _ ↦ bl_eq_empty.1 q1 k)
    have hY3 := put h hY2 (j := m) (c := p.2.2)
      (unblocked_update (fun e ↦ hqr e.symm) fun k _ ↦
        unblocked_update (fun e ↦ hpr e.symm) (fun k _ ↦ bl_eq_empty.1 r1 k) k)
    have hY4 := put h hY3 (j := i) (c := a) (unblocked_update r2 fun k hk ↦ by
      by_cases e : k = l
      · subst e; simpa using q2
      rw [update_of_ne e]
      by_cases e' : k = j
      · subst e'; simpa using p2
      rw [update_of_ne e']
      exact not_adj_of_bl hu.subset (by simp [hk, e, e']))
    have h1 := (B.least _ hY4).trans (ev_mono B.Q0 fun τ ↦
      agr_four (X := X) (τ := τ) hs (i, a) (m, p.2.2) (l, p.2.1) (j, p.1) him hil hlm hij hjm hjl)
    have h2 : ev Q (fun τ ↦ low (d * t) X τ i + chg (d * t) X τ (i, a) * (fac (d * t) τ (m, p.2.2) *
        (fac (d * t) τ (l, p.2.1) * fac (d * t) τ (j, p.1))) + chg (d * t) X τ (m, p.2.2) *
          (fac (d * t) τ (l, p.2.1) * fac (d * t) τ (j, p.1)) + chg (d * t) X τ (l, p.2.1) *
            fac (d * t) τ (j, p.1) + chg (d * t) X τ (j, p.1)) =
        ev Q (fun τ ↦ low (d * t) X τ i) +
          (f (i, a) + f (j, p.1) + f (l, p.2.1) + f (m, p.2.2) + x p) := by
      simp only [hf, fee, x, ← ev_add]
      congr 1
      funext τ
      unfold cross3
      ring
    linarith [h1.trans_eq h2]
  -- the average over the thresholds
  set g' := g - f (i, a) with hg'
  let pr (k : ι) (θ : ℝ) : ℝ := ∑ b, 1 / (d : ℝ) * (if 0 < θ ∧ θ ≤ f (k, b) then 1 else 0)
  have apr (k) : Avg (g' / 3) (pr k) (∑ b, 1 / (d : ℝ) * f (k, b)) :=
    Avg.sum _ fun b _ ↦ (Avg.ind (f0 _) (by linarith)).mul (by positivity)
  let top (p : κ × κ × κ) : ℝ := max (f (j, p.1)) (max (f (l, p.2.1)) (f (m, p.2.2)))
  have aT : Avg (g' / 3) (fun θ ↦ ∑ p ∈ T, 2 / (d : ℝ) ^ 3 *
      (if top p < θ ∧ θ ≤ g' / 3 then 1 else 0)) (∑ p ∈ T, 2 / (d : ℝ) ^ 3 * (x p / 3)) := by
    refine Avg.sum _ fun p hp ↦ (Avg.ind (div_nonneg (x0 p) (by norm_num)) ?_).mul (by positivity)
    have := pay p hp
    have t1 : f (j, p.1) ≤ top p := le_max_left _ _
    have t2 : f (l, p.2.1) ≤ top p := (le_max_left _ _).trans (le_max_right _ _)
    have t3 : f (m, p.2.2) ≤ top p := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have key := ((((apr j).add (apr l)).add (apr m)).add aT).le (W := W) (by linarith)
    fun θ h0 h1 ↦ by
      let S' (k : ι) : Finset κ := {b ∈ S k | f (k, b) < θ}
      have c1 := card_drop hd (S j) (fun b ↦ f (j, b)) θ h0
      have c2 := card_drop hd (S l) (fun b ↦ f (l, b)) θ h0
      have c3 := card_drop hd (S m) (fun b ↦ f (m, b)) θ h0
      have c4 := triples_ge h (S' j) (S' l) (S' m) hjl hjm hlm
      have c5 : (2 : ℝ) * ((#(triples h (S' j) (S' l) (S' m) j l m) : ℝ) / d ^ 3) ≤
          ∑ p ∈ T, 2 / (d : ℝ) ^ 3 * (if top p < θ ∧ θ ≤ g' / 3 then 1 else 0) := by
        rw [← mul_sum, show ∀ y : ℝ, 2 * (y / (d : ℝ) ^ 3) = 2 / (d : ℝ) ^ 3 * y by intro y; ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        refine Nat.cast_le.2 (card_le_card fun p hp ↦ ?_)
        simp only [T, triples, S', mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨⟨⟨hp.1.1.1, hp.1.2.1.1, hp.1.2.2.1⟩, hp.2⟩,
          max_lt hp.1.1.2 (max_lt hp.1.2.1.2 hp.1.2.2.2), h1⟩
      have := hS j hj
      have := hS l hl
      have := hS m hm
      simp only [pr, S'] at *
      linarith
  have eR (k) : ∑ b, 1 / (d : ℝ) * f (k, b) = R k := sum_congr rfl fun b _ ↦ by ring
  rw [eR, eR, eR] at key
  -- the cross terms
  have hx : ∑ p ∈ T, 2 / (d : ℝ) ^ 3 * x p ≤ f (i, a) * (2 * ((2 + t) ^ 3 - 8)) +
      R m * (2 * ((2 + t) ^ 2 - 4)) + R l * (4 * t) := by
    have e2 : ∑ p, 2 / (d : ℝ) ^ 3 * x p = f (i, a) * (2 * ((2 + t) ^ 3 - 8)) +
        R m * (2 * ((2 + t) ^ 2 - 4)) + R l * (4 * t) := by
      have e3 := congrArg (ev Q) (funext fun τ ↦
        sum_cross3 (t := t) (X := X) h τ (i, a) j l m)
      simp only [ev_sum, ev_mul, ev_add] at e3
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      refine e3.trans ?_
      have e4 (c : ℝ) (φ : (ι → κ) → ℝ) : ev Q (fun τ ↦ φ τ * c) = ev Q φ * c := by
        rw [mul_comm, ← ev_mul]; simp only [mul_comm]
      have e5 (c : ℝ) (φ : (ι → κ) → ℝ) : ev Q (fun τ ↦ φ τ / c) = ev Q φ / c := by
        simp only [div_eq_mul_inv, e4]
      simp only [e4, ev_sum, e5, R, hf, fee]
    rw [← e2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ ↦
      mul_nonneg (by positivity) (x0 p)
  have e6 : ∑ p ∈ T, 2 / (d : ℝ) ^ 3 * (x p / 3) = (∑ p ∈ T, 2 / (d : ℝ) ^ 3 * x p) / 3 := by
    rw [sum_div]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [e6] at key
  have b1 : 2 * ((2 + t) ^ 3 - 8) ≤ 3 := by nlinarith [mul_nonneg ht ht]
  have b2 : 2 * ((2 + t) ^ 2 - 4) ≤ 1 := by nlinarith
  have k1 := mul_le_mul_of_nonneg_left b1 (f0 (i, a))
  have k2 := mul_le_mul_of_nonneg_left b2 (R0 m)
  have k3 := mul_le_mul_of_nonneg_left (by linarith : 4 * t ≤ 1) (R0 l)
  have k4 := mul_le_mul_of_nonneg_right hW1 (f0 (i, a))
  have : W * g = W * f (i, a) + W * g' := by rw [hg']; ring
  linarith [R0 j]

end

end Helpers

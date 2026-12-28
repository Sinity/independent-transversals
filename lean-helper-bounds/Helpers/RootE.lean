import Helpers.RootD

/-!
# All roots
-/

namespace Helpers

open Finset Function
open ConstantTen (Closed deg bl mem_bl bl_eq_empty)
open MoreTransversals
open Potential

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {D : Finset ι} {X : ι → κ}
  {F : Finset (ι → κ)} {i j l m : ι} {a b c : κ} {u : ι × κ} {t g W : ℝ} {Q : (ι → κ) → ℝ}

/-- A sum over a set with one value for the removed elements. -/
theorem sum_keep (S : Finset κ) (P : κ → Prop) [DecidablePred P] (f : κ → ℝ) (r e : ℝ) :
    ∑ c ∈ S, r * (if P c then f c else e) =
      ∑ c ∈ S with P c, r * f c + r * e * ((#S : ℝ) - #{c ∈ S | P c}) := by
  have h1 : (#S : ℝ) = #{b ∈ S | P b} + #{b ∈ S | ¬ P b} := by
    exact_mod_cast (card_filter_add_card_filter_not (s := S) P).symm
  rw [← sum_filter_add_sum_filter_not S P, h1]
  congr 1
  · exact sum_congr rfl fun c hc ↦ by rw [ite_eq_left (mem_filter.1 hc).2]
  · rw [sum_congr rfl fun c hc ↦ by rw [ite_eq_right (mem_filter.1 hc).2], sum_const, nsmul_eq_mul]
    ring

/-- One row at one threshold. -/
theorem row_pt (u : ι × κ) {σ σ' : Bool} (hσ : σ' = !σ) (g : ℝ) (j l : ι) (θ : ℝ) :
    let A : (ι → κ) → ℝ := fun τ ↦ chg (d * t) X τ u
    let S : Finset κ := {c ∈ fr G X u j | keep σ g (price Q d t X A (j, c)) θ}
    let I : Finset κ := {c ∈ sg G D X u j | keep σ g (price Q d t X A (j, c)) θ}
    let T : Finset κ := {z ∈ fr G X u l | keep σ' g (price Q d t X A (l, z)) θ}
    let C : κ → ι → Finset κ := fun c m ↦ {q ∈ MoreTransversals.comp G X u (j, c) m |
      keep σ g (price Q d t X A (j, c) + price Q d t X (acc d t X A (j, c)) (m, q)) θ}
    ∑ c, 1 / (d : ℝ) * pt G d D X t Q u σ g j l c θ =
      2 * (((#(fr G X u j) : ℝ) - #S) / d) + ((#(sg G D X u j) : ℝ) - #I) / d +
        ∑ c ∈ I, 1 / (d : ℝ) * lost G d X u C j l c +
          2 * ∑ c ∈ I, 1 / (d : ℝ) * fill G d X C T j l c +
            4 * ((#(duo G S T j l) : ℝ) / d ^ 2) := by
  subst hσ
  intro A S I T C
  have dis : ∀ c ∈ fr G X u j, c ∉ sg G D X u j := fun c h1 h2 ↦ by
    obtain ⟨m, -, hm⟩ := (mem_filter.1 h2).2.2
    rw [(mem_filter.1 h1).2.1] at hm
    exact absurd hm.symm (singleton_nonempty m).ne_empty
  have e1 : ∑ c, 1 / (d : ℝ) * pt G d D X t Q u σ g j l c θ =
      ∑ c ∈ fr G X u j, 1 / (d : ℝ) * (if keep σ g (price Q d t X A (j, c)) θ then
        4 * ((#(off G T (j, c) l) : ℝ) / d) else 2) +
      ∑ c ∈ sg G D X u j, 1 / (d : ℝ) * (if keep σ g (price Q d t X A (j, c)) θ then
        lost G d X u C j l c + 2 * fill G d X C T j l c else 1) := by
    have ex (S : Finset κ) (f : κ → ℝ) : ∑ c ∈ S, f c = ∑ c, if c ∈ S then f c else 0 := by
      rw [sum_ite_mem, univ_inter]
    rw [ex (fr G X u j), ex (sg G D X u j), ← sum_add_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases h1 : c ∈ fr G X u j
    · simp only [pt, h1, dis c h1, if_true, if_false, add_zero]
      rfl
    by_cases h2 : c ∈ sg G D X u j
    · simp only [pt, h1, h2, if_true, if_false, zero_add]
      rfl
    · simp [pt, h1, h2]
  have e2 : (#(duo G S T j l) : ℝ) = ∑ c ∈ S, (#(off G T (j, c) l) : ℝ) :=
    card_product_filter _ _ _ _
  rw [e1, sum_keep, sum_keep, e2]
  have e3 : ∑ c ∈ S, 1 / (d : ℝ) * (4 * ((#(off G T (j, c) l) : ℝ) / d)) =
      4 * ((∑ c ∈ S, (#(off G T (j, c) l) : ℝ)) / d ^ 2) := by
    rw [sum_div, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have e4 : ∑ c ∈ I, 1 / (d : ℝ) * (lost G d X u C j l c + 2 * fill G d X C T j l c) =
      ∑ c ∈ I, 1 / (d : ℝ) * lost G d X u C j l c +
        2 * ∑ c ∈ I, 1 / (d : ℝ) * fill G d X C T j l c := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  change ∑ c ∈ S, 1 / (d : ℝ) * (4 * ((#(off G T (j, c) l) : ℝ) / d)) + _ +
    (∑ c ∈ I, 1 / (d : ℝ) * (lost G d X u C j l c + 2 * fill G d X C T j l c) + _) = _
  rw [e3, e4]
  ring

/-- **Two blockers.** -/
theorem root_d (B : Base G d F X Q t i g) (hi : i ∈ D) (hj : j ∉ D) (hl : l ∉ D) (hjl : j ≠ l)
    (hu : bl G X (i, a) = {j, l}) (hW : W ≤ 2 - L3 G d D X j - L3 G d D X l) (hW0 : 0 ≤ W) :
    W * g ≤ tree G d X t (fee Q d t X) (i, a) := by
  have h := B.closed
  have hd := h.d_pos
  have ht := B.t0
  have ht1 := B.t1
  have f0 := B.fee0
  have hW2 : W ≤ 2 := by
    linarith [L3_nonneg (G := G) (d := d) (D := D) (X := X) j,
      L3_nonneg (G := G) (d := d) (D := D) (X := X) l]
  rcases le_or_gt (g - fee Q d t X (i, a)) 0 with hg | hg
  · have := mul_le_mul hW2 (by linarith : g ≤ fee Q d t X (i, a)) B.g0 (by norm_num)
    linarith [tree_ge B (i, a), f0 (i, a)]
  set g' := g - fee Q d t X (i, a) with hg'
  have dom := (Dom.sum univ fun c _ ↦ (dom_pt B hi hj hl hjl hu.subset true c).mul
      (by positivity : (0 : ℝ) ≤ 1 / d)).add
    (Dom.sum univ fun c _ ↦ (dom_pt B hi hl hj hjl.symm (by rw [hu, pair_comm]) false c).mul
      (by positivity : (0 : ℝ) ≤ 1 / d))
  have key := dom.le (W := W) hg.le fun θ h0 h1 ↦ by
    refine hW.trans ?_
    have r1 := row_pt (G := G) (D := D) (X := X) (Q := Q) (d := d) (t := t) (i, a)
      (σ := true) (σ' := false) rfl g' j l θ
    have r2 := row_pt (G := G) (D := D) (X := X) (Q := Q) (d := d) (t := t) (i, a)
      (σ := false) (σ' := true) rfl g' l j θ
    let A : (ι → κ) → ℝ := fun τ ↦ chg (d * t) X τ (i, a)
    have pd := pair_drop (D := D) (X := X) (u := (i, a)) h hj hl hjl
      (S := {c ∈ fr G X (i, a) j | keep true g' (price Q d t X A (j, c)) θ})
      (T := {c ∈ fr G X (i, a) l | keep false g' (price Q d t X A (l, c)) θ})
      (I := {c ∈ sg G D X (i, a) j | keep true g' (price Q d t X A (j, c)) θ})
      (J := {c ∈ sg G D X (i, a) l | keep false g' (price Q d t X A (l, c)) θ})
      (C := fun c m ↦ {q ∈ MoreTransversals.comp G X (i, a) (j, c) m |
        keep true g' (price Q d t X A (j, c) + price Q d t X (acc d t X A (j, c)) (m, q)) θ})
      (C' := fun c m ↦ {q ∈ MoreTransversals.comp G X (i, a) (l, c) m |
        keep false g' (price Q d t X A (l, c) + price Q d t X (acc d t X A (l, c)) (m, q)) θ})
      (filter_subset _ _) (filter_subset _ _) (filter_subset _ _) (filter_subset _ _)
      (fun c m ↦ filter_subset _ _) fun c m ↦ filter_subset _ _
    have p4 : 0 ≤ 4 * ((#(duo G {c ∈ fr G X (i, a) l | keep false g' (price Q d t X A (l, c)) θ}
      {z ∈ fr G X (i, a) j | keep true g' (price Q d t X A (j, z)) θ} l j) : ℝ) / d ^ 2) := by
      positivity
    dsimp only [A] at pd p4
    dsimp only at r1 r2
    rw [r1, r2]
    linarith
  have total : ∀ j : ι, ∑ c, 1 / (d : ℝ) * bill G Q d t X (i, a) (j, c) =
      ∑ c, (c1 G X t (j, c) * fee Q d t X (j, c) + pass G d X t (fee Q d t X) (j, c)) / d +
        fee Q d t X (i, a) * (7 * t) := by
    intro j
    have e1 : ∑ c, ev Q (fun τ ↦ chg (d * t) X τ (i, a) * bon (d * t) τ (j, c)) / d =
      fee Q d t X (i, a) * t := sum_ev_bon hd _ j
    have e3 : ∑ _c : κ, 1 / (d : ℝ) * (fee Q d t X (i, a) * (2 * t)) =
        fee Q d t X (i, a) * (2 * t) * 2 := by
      rw [← sum_mul, sum_one h]; ring
    have e2 : ∑ c, 1 / (d : ℝ) * (ev Q (fun τ ↦ chg (d * t) X τ (i, a) * bon (d * t) τ (j, c)) *
        3) = fee Q d t X (i, a) * t * 3 := by
      rw [← e1, sum_mul]
      exact sum_congr rfl fun _ _ ↦ by ring
    simp only [bill, mul_add, sum_add_distrib, e2, e3]
    have e4 (f : κ → ℝ) : ∑ c, 1 / (d : ℝ) * f c = ∑ c, f c / d :=
      sum_congr rfl fun _ _ ↦ by ring
    simp only [e4, add_div, sum_add_distrib]
    ring
  rw [total, total] at key
  have h3 : tree G d X t (fee Q d t X) (i, a) = 4 * fee Q d t X (i, a) +
      up G d X (fun w ↦ c1 G X t w * fee Q d t X w + pass G d X t (fee Q d t X) w) (i, a) := by
    simp [tree, up3, pass, hu, card_pair hjl]
  rw [h3, up_two hjl hu]
  have h4 := mul_le_mul_of_nonneg_right hW2 (f0 (i, a))
  have h5 := mul_le_mul_of_nonneg_left (by linarith : 14 * t ≤ 1) (f0 (i, a))
  have h6 : W * g = W * fee Q d t X (i, a) + W * g' := by rw [hg']; ring
  rw [h6]
  linarith [f0 (i, a)]

/-- **Every root.** -/
theorem root (B : Base G d F X Q t i g) (hi : i ∈ D) (a : κ) :
    (4 - bad G X (i, a) - 3 * hit G D X (i, a) - charge G X (L3 G d D X) (i, a)) * g ≤
      tree G d X t (fee Q d t X) (i, a) := by
  have g1 := bad_nonneg (G := G) (X := X) (i, a)
  have g2 := hit_nonneg (G := G) (D := D) (X := X) (i, a)
  have g3 := charge_nonneg (G := G) (X := X) (L3_nonneg (G := G) (d := d) (D := D) (X := X)) (i, a)
  have t0 : 0 ≤ tree G d X t (fee Q d t X) (i, a) :=
    (mul_nonneg (by norm_num) (B.fee0 _)).trans (tree_ge B (i, a))
  rcases le_or_gt (4 - bad G X (i, a) - 3 * hit G D X (i, a) -
    charge G X (L3 G d D X) (i, a)) 0 with hW | hW
  · exact (mul_nonpos_of_nonpos_of_nonneg hW B.g0).trans t0
  by_cases hu : bl G X (i, a) = ∅
  · exact root_free B hu (by linarith)
  have hb1 := one_le_bad hu
  by_cases hD : Disjoint (bl G X (i, a)) D
  swap
  · rw [hit_eq_one hD] at hW
    linarith
  have hcard := card_pos.2 (ne_empty_iff_nonempty.1 hu)
  rcases (by omega : #(bl G X (i, a)) = 1 ∨ #(bl G X (i, a)) = 2 ∨ #(bl G X (i, a)) = 3 ∨
    4 ≤ #(bl G X (i, a))) with hc | hc | hc | hc
  · obtain ⟨j, hj⟩ := card_eq_one.1 hc
    have hjD : j ∉ D := fun e ↦ disjoint_left.1 hD (by simp [hj]) e
    refine root_b B hi hjD hj ?_ hW.le
    have : bad G X (i, a) = 1 := by simp [bad, hc]
    have : charge G X (L3 G d D X) (i, a) = L3 G d D X j := by simp [charge, hj]
    linarith
  · obtain ⟨j, l, hjl, hj⟩ := card_eq_two.1 hc
    have hjD : j ∉ D := fun e ↦ disjoint_left.1 hD (by simp [hj]) e
    have hlD : l ∉ D := fun e ↦ disjoint_left.1 hD (by simp [hj]) e
    refine root_d B hi hjD hlD hjl hj ?_ hW.le
    have : bad G X (i, a) = 2 := by simp [bad, hc]
    have : charge G X (L3 G d D X) (i, a) = L3 G d D X j + L3 G d D X l := by
      rw [charge, hj, sum_pair hjl]
    linarith
  · obtain ⟨j, l, m, hjl, hjm, hlm, hj⟩ := card_eq_three.1 hc
    have hjD : j ∉ D := fun e ↦ disjoint_left.1 hD (by simp [hj]) e
    have hlD : l ∉ D := fun e ↦ disjoint_left.1 hD (by simp [hj]) e
    have hmD : m ∉ D := fun e ↦ disjoint_left.1 hD (by simp [hj]) e
    refine root_c B hi hjD hlD hmD hjl hjm hlm hj ?_ hW.le
    have : bad G X (i, a) = 3 := by simp [bad, hc]
    have : charge G X (L3 G d D X) (i, a) = L3 G d D X j + (L3 G d D X l + L3 G d D X m) := by
      rw [charge, hj, sum_insert (by simp [hjl, hjm]), sum_pair hlm]
    linarith
  · have : (4 : ℝ) ≤ bad G X (i, a) := by unfold bad; exact_mod_cast hc
    linarith

/-- **Three helpers**: at a member with least potential, normalised to one, the potentials without
one row have at least the mean `4 / (5 + 10 t)`. -/
theorem early_mean (h : Closed G d F) (hX : X ∈ F) (hQ : ∀ τ, 0 ≤ Q τ) (ht : 0 ≤ t) (ht1 : t ≤ 3 / 50)
    (one : pot Q (d * t) univ X = 1) (least : ∀ Y ∈ F, 1 ≤ pot Q (d * t) univ Y) :
    4 * Fintype.card ι ≤ (5 + 10 * t) * ∑ i, pot Q (d * t) (univ.erase i) X := by
  have hd := h.d_pos
  have hs : 0 ≤ d * t := by positivity
  let r (i : ι) : ℝ := pot Q (d * t) (univ.erase i) X
  have er (i) : r i = ev Q (fun τ ↦ low (d * t) X τ i) := rfl
  have r0 (i) : 0 ≤ r i := ev_nonneg hQ fun τ ↦ low_nonneg hs i
  have r1 (i) : r i ≤ 1 := by
    rw [← one]
    exact ev_mono hQ fun τ ↦ agr_sub hs (erase_subset _ _)
  have B (i) : Base G d F X Q t i (1 - r i) := ⟨h, hX, hQ, ht, ht1, by linarith [r1 i], fun Y hY ↦ by
    rw [← er]
    have : pot Q (d * t) univ Y = ev Q fun τ ↦ agr (d * t) univ Y τ := rfl
    linarith [least Y hY]⟩
  set f := fee Q d t X with hf
  have f0 (v) : 0 ≤ f v := ev_nonneg hQ fun _ ↦ chg_nonneg hs v
  have T0 (v : ι × κ) : 0 ≤ tree G d X t f v :=
    (mul_nonneg (by norm_num) (f0 _)).trans (tree_ge (B v.1) v)
  -- the sum of the charges of a row
  have row (i : ι) : ∑ a, f (i, a) / d = t * r i := by
    have := sum_ev_bon (Q := Q) (t := t) hd (fun τ ↦ low (d * t) X τ i) i
    rw [er, mul_comm t, ← this]
    rfl
  let V (θ : ℝ) (i : ι) : ℝ := ∑ a, (4 - bad G X (i, a) - 3 * hit G {k | θ ≤ 1 - r k} X (i, a) -
    charge G X (L3 G d {k | θ ≤ 1 - r k} X) (i, a)) / d
  have hV (θ : ℝ) (i : ι) (hi : θ ≤ 1 - r i) : V θ i * (1 - r i) ≤ ∑ a, tree G d X t f (i, a) / d := by
    rw [sum_mul]
    refine sum_le_sum fun a _ ↦ ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (root (B i) (by simpa using hi) a) hd.le
  let Z (i : ι) : ℝ := (∑ a, tree G d X t f (i, a) / d) / (1 - r i)
  have Z0 (i) : 0 ≤ Z i :=
    div_nonneg (sum_nonneg fun a _ ↦ div_nonneg (T0 _) hd.le) (by linarith [r1 i])
  -- the average over the level sets
  have dom : Dom 1 (fun θ ↦ ∑ i, (Z i * (if 0 < θ ∧ θ ≤ 1 - r i then 1 else 0) +
      5 * (if 1 - r i < θ ∧ θ ≤ 1 then 1 else 0))) (∑ i, (Z i * (1 - r i) + 5 * r i)) :=
    Dom.sum _ fun i _ ↦ (Dom.mul (Z0 i) ⟨_, Avg.ind (by linarith [r1 i]) (by linarith),
      fun _ _ _ ↦ le_rfl⟩).add (Dom.mul (by norm_num) ⟨_, Avg.ind (r0 i) (by linarith),
        fun _ _ _ ↦ le_rfl⟩)
  have key := dom.le (W := 4 * Fintype.card ι) zero_le_one fun θ h0 h1 ↦ by
    let D : Finset ι := {k | θ ≤ 1 - r k}
    have g1 := sum_gain (X := X) (D := D) h
    have g2 : (5 * #D - Fintype.card ι : ℝ) ≤ ∑ i ∈ D, V θ i := by
      rw [← le_div_iff₀ hd, sum_div] at g1
      refine g1.trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
      rw [sum_div]
    have g3 : ∑ i ∈ D, V θ i ≤ ∑ i, Z i * (if 0 < θ ∧ θ ≤ 1 - r i then 1 else 0) := by
      rw [sum_filter]
      refine sum_le_sum fun i _ ↦ ?_
      by_cases hi : θ ≤ 1 - r i
      · rw [ite_eq_left hi, ite_eq_left ⟨h0, hi⟩, mul_one, le_div_iff₀ (h0.trans_le hi)]
        exact hV θ i hi
      · rw [ite_eq_right hi, ite_eq_right fun e ↦ hi e.2, mul_zero]
    have g4 : ∑ i, 5 * (if 1 - r i < θ ∧ θ ≤ 1 then (1 : ℝ) else 0) =
        5 * (Fintype.card ι - #D) := by
      rw [← mul_sum]
      congr 1
      have e1 : (∑ i, if 1 - r i < θ ∧ θ ≤ 1 then (1 : ℝ) else 0) = #{i | ¬ θ ≤ 1 - r i} := by
        rw [card_filter, Nat.cast_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases hi : θ ≤ 1 - r i
        · simp [hi]
        · simp [hi, not_le.1 hi, h1]
      have e2 := card_filter_add_card_filter_not (s := (univ : Finset ι)) fun i ↦ θ ≤ 1 - r i
      have e3 : (#D : ℝ) + #{i | ¬ θ ≤ 1 - r i} = Fintype.card ι := by
        rw [← card_univ]; exact_mod_cast e2
      rw [e1]
      linarith
    rw [sum_add_distrib, g4]
    linarith
  have total : ∑ i, Z i * (1 - r i) ≤ 10 * (t * ∑ i, r i) := by
    calc
      _ ≤ ∑ i, ∑ a, tree G d X t f (i, a) / d := sum_le_sum fun i _ ↦ by
        rcases (r1 i).eq_or_lt with e | e
        · rw [e, sub_self, mul_zero]
          exact sum_nonneg fun a _ ↦ div_nonneg (T0 _) hd.le
        · exact (div_mul_cancel₀ _ (by linarith)).le
      _ = ∑ v, tree G d X t f v / d := 
        (Fintype.sum_prod_type (fun v : ι × κ ↦ tree G d X t f v / d)).symm
      _ ≤ 10 * ∑ v, f v / d := tree_sum h f0 ht (by linarith)
      _ = _ := by
        rw [Fintype.sum_prod_type (fun v : ι × κ ↦ f v / d), sum_congr rfl fun i _ ↦ row i,
          ← mul_sum]
  rw [sum_add_distrib, ← mul_sum, mul_one] at key
  change _ ≤ (5 + 10 * t) * ∑ i, r i
  linarith

end

end Helpers

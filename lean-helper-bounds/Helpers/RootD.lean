import Helpers.Drop

/-!
# Roots with two blockers

One threshold serves both rows: a label of the first row is kept if its price is below the
threshold, and a label of the second row if its price is at most the gain minus the threshold.
-/

namespace Helpers

open Finset Function
open ConstantTen (Closed deg bl mem_bl bl_eq_empty)
open MoreTransversals
open Potential

noncomputable section

/-- A function that is dominated on `(0, g]` by a function with the average `C / g`. -/
def Dom (g : ℝ) (ψ : ℝ → ℝ) (C : ℝ) : Prop :=
  ∃ φ, Avg g φ C ∧ ∀ θ, 0 < θ → θ ≤ g → ψ θ ≤ φ θ

theorem Dom.add {g C C' : ℝ} {f f' : ℝ → ℝ} (h : Dom g f C) (h' : Dom g f' C') :
    Dom g (fun θ ↦ f θ + f' θ) (C + C') := by
  obtain ⟨φ, a, b⟩ := h
  obtain ⟨φ', a', b'⟩ := h'
  exact ⟨_, a.add a', fun θ h0 h1 ↦ add_le_add (b θ h0 h1) (b' θ h0 h1)⟩

theorem Dom.sum {K : Type*} (S : Finset K) {g : ℝ} {C : K → ℝ} {f : K → ℝ → ℝ}
    (h : ∀ k ∈ S, Dom g (f k) (C k)) : Dom g (fun θ ↦ ∑ k ∈ S, f k θ) (∑ k ∈ S, C k) := by
  classical
  choose! φ a b using h
  exact ⟨_, Avg.sum S a, fun θ h0 h1 ↦ sum_le_sum fun k hk ↦ b k hk θ h0 h1⟩

theorem Dom.mul {g C c : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c) (h : Dom g f C) :
    Dom g (fun θ ↦ c * f θ) (c * C) := by
  obtain ⟨φ, a, b⟩ := h
  exact ⟨_, a.mul hc, fun θ h0 h1 ↦ mul_le_mul_of_nonneg_left (b θ h0 h1) hc⟩

theorem Dom.mono {g C C' : ℝ} {f f' : ℝ → ℝ} (h : Dom g f C) (hC : C ≤ C')
    (hf : ∀ θ, 0 < θ → θ ≤ g → f' θ ≤ f θ) : Dom g f' C' := by
  obtain ⟨φ, a, b⟩ := h
  exact ⟨φ, ⟨a.1, a.2.trans hC⟩, fun θ h0 h1 ↦ (hf θ h0 h1).trans (b θ h0 h1)⟩

theorem Dom.le {g W C : ℝ} {f : ℝ → ℝ} (hg : 0 ≤ g) (h : Dom g f C)
    (hW : ∀ θ, 0 < θ → θ ≤ g → W ≤ f θ) : W * g ≤ C := by
  obtain ⟨φ, a, b⟩ := h
  exact a.le hg fun θ h0 h1 ↦ (hW θ h0 h1).trans (b θ h0 h1)

/-- Is a label with the price `p` kept? -/
def keep (σ : Bool) (g p θ : ℝ) : Prop := if σ then p < θ else θ ≤ g - p

instance (σ : Bool) (g p θ : ℝ) : Decidable (keep σ g p θ) := Classical.propDecidable _

theorem dom_dead (σ : Bool) {g p : ℝ} (hp : 0 ≤ p) :
    Dom g (fun θ ↦ if keep σ g p θ then 0 else 1) p := by
  cases σ
  · refine ⟨_, Avg.ind (lo := g - p) (hi := g) hp (by linarith), fun θ h0 h1 ↦ ?_⟩
    simp only [keep, Bool.false_eq_true, if_false]
    by_cases a : θ ≤ g - p
    · rw [ite_eq_left a]
      split_ifs <;> norm_num
    · rw [ite_eq_right a, ite_eq_left ⟨not_le.1 a, h1⟩]
  · refine ⟨_, Avg.ind (lo := 0) (hi := p) hp (by linarith), fun θ h0 h1 ↦ ?_⟩
    simp only [keep, if_true]
    by_cases a : p < θ
    · rw [ite_eq_left a]
      split_ifs <;> norm_num
    · rw [ite_eq_right a, ite_eq_left ⟨h0, not_lt.1 a⟩]

theorem dom_rem (σ : Bool) {g p e : ℝ} (he : 0 ≤ e) :
    Dom g (fun θ ↦ if keep σ g p θ ∧ ¬ keep σ g (p + e) θ then 1 else 0) e := by
  cases σ
  · refine ⟨_, Avg.ind (lo := g - (p + e)) (hi := g - p) he (by linarith), fun θ h0 h1 ↦ ?_⟩
    simp only [keep, Bool.false_eq_true, if_false, not_le]
    exact (if_congr and_comm rfl rfl).le
  · refine ⟨_, Avg.ind (lo := p) (hi := p + e) he (by linarith), fun θ h0 h1 ↦ ?_⟩
    simp only [keep, if_true, not_lt]
    exact le_rfl

theorem dom_both (σ : Bool) {g p p' x : ℝ} (hx : 0 ≤ x) (h : g ≤ p + p' + x) :
    Dom g (fun θ ↦ if keep σ g p θ ∧ keep (!σ) g p' θ then 1 else 0) x := by
  cases σ
  · refine ⟨_, Avg.ind (lo := p') (hi := g - p) hx (by linarith), fun θ h0 h1 ↦ ?_⟩
    simp only [keep, Bool.false_eq_true, if_false, Bool.not_false, if_true]
    exact (if_congr and_comm rfl rfl).le
  · refine ⟨_, Avg.ind (lo := p) (hi := g - p') hx (by linarith), fun θ h0 h1 ↦ ?_⟩
    simp only [keep, if_true, Bool.not_true, Bool.false_eq_true, if_false]
    exact le_rfl

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {D : Finset ι} {X : ι → κ}
  {F : Finset (ι → κ)} {i j l m : ι} {a b c : κ} {u : ι × κ} {t g W : ℝ} {Q : (ι → κ) → ℝ}

/-- The price of `v` after the labels with the charge `A`. -/
def price (Q : (ι → κ) → ℝ) (d : ℕ) (t : ℝ) (X : ι → κ) (A : (ι → κ) → ℝ) (v : ι × κ) : ℝ :=
  ev Q (fun τ ↦ A τ * bon (d * t) τ v) + fee Q d t X v

theorem price_nonneg (B : Base G d F X Q t i g) {A : (ι → κ) → ℝ} (hA : ∀ τ, 0 ≤ A τ)
    (v : ι × κ) : 0 ≤ price Q d t X A v :=
  add_nonneg (ev_nonneg B.Q0 fun τ ↦ mul_nonneg (hA τ) (bon_nonneg B.s0 _)) (B.fee0 v)

theorem sum_price (hd : (0 : ℝ) < d) (A : (ι → κ) → ℝ) (j : ι) :
    ∑ b, 1 / (d : ℝ) * price Q d t X A (j, b) = ev Q A * t + ∑ b, fee Q d t X (j, b) / d := by
  rw [← sum_ev_bon hd A j, ← sum_add_distrib]
  exact sum_congr rfl fun b _ ↦ by simp only [price]; ring

variable (G d D X Q t) in
/-- What one label of the row `j` contributes at the threshold `θ`; the other row is `l`. -/
def pt (u : ι × κ) (σ : Bool) (g : ℝ) (j l : ι) (c : κ) (θ : ℝ) : ℝ :=
  let A : (ι → κ) → ℝ := fun τ ↦ chg (d * t) X τ u
  let T : Finset κ := {z ∈ fr G X u l | keep (!σ) g (price Q d t X A (l, z)) θ}
  let C : κ → ι → Finset κ := fun c m ↦ {q ∈ MoreTransversals.comp G X u (j, c) m |
    keep σ g (price Q d t X A (j, c) + price Q d t X (acc d t X A (j, c)) (m, q)) θ}
  if c ∈ fr G X u j then
    (if keep σ g (price Q d t X A (j, c)) θ then 4 * ((#(off G T (j, c) l) : ℝ) / d) else 2)
  else if c ∈ sg G D X u j then
    (if keep σ g (price Q d t X A (j, c)) θ then
      lost G d X u C j l c + 2 * fill G d X C T j l c else 1)
  else 0

/-- The bound for the average of `pt`. -/
def bill (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj] (Q : (ι → κ) → ℝ) (d : ℕ) (t : ℝ)
    (X : ι → κ) (u v : ι × κ) : ℝ :=
  c1 G X t v * fee Q d t X v + pass G d X t (fee Q d t X) v +
    (ev Q (fun τ ↦ chg (d * t) X τ u * bon (d * t) τ v) * 3 + fee Q d t X u * (2 * t))

/-- Two helpers in the rows of the two blockers. -/
theorem pay_two (B : Base G d F X Q t i g) (hu : bl G X (i, a) ⊆ {j, l}) (hj : j ≠ i)
    (hl : l ≠ i) (hjl : j ≠ l) (hc : bl G X (j, c) ⊆ {l}) (huc : ¬ G.Adj (i, a) (j, c))
    (hz : b ∈ off G (fr G X (i, a) l) (j, c) l) :
    g - fee Q d t X (i, a) ≤ price Q d t X (fun τ ↦ chg (d * t) X τ (i, a)) (j, c) +
      price Q d t X (fun τ ↦ chg (d * t) X τ (i, a)) (l, b) +
        ev Q (fun τ ↦ (chg (d * t) X τ (i, a) * bon (d * t) τ (j, c) + chg (d * t) X τ (j, c)) *
          bon (d * t) τ (l, b)) := by
  have h := B.closed
  simp only [off, fr, mem_filter, mem_univ, true_and] at hz
  obtain ⟨⟨z1, z2⟩, z3⟩ := hz
  have hY := put h (put h B.mem (bl_eq_empty.1 z1)) (j := j) (c := c)
    (unblocked_update z3 fun k hk ↦ not_adj_of_bl hc (by simpa using hk))
  have h1 := B.pay3 (a := a) (v := (j, c)) (w := (l, b)) hj hl hjl.symm
    (put h hY (unblocked_update huc fun k hk ↦ by
      by_cases e : k = l
      · subst e; simpa using z2
      · rw [update_of_ne e]
        exact not_adj_of_bl hu (by simp [hk, e])))
  refine (sub_le_sub_right h1 _).trans (le_of_eq ?_)
  rw [sub_eq_iff_eq_add]
  simp only [price, fee, ← ev_add]
  congr 1
  funext τ
  simp only [acc, fac]
  ring

/-- A third helper in the row of the blocker of the first. -/
theorem pay_three (B : Base G d F X Q t i g) (hu : bl G X (i, a) ⊆ {j, l}) (hj : j ≠ i)
    (hl : l ≠ i) (hm : m ≠ i) (hjl : j ≠ l) (hml : m ≠ l) (hc : bl G X (j, c) = {m})
    (huc : ¬ G.Adj (i, a) (j, c)) {z q : κ}
    (hp : (z, q) ∈ duo G (off G (fr G X (i, a) l) (j, c) l)
      (MoreTransversals.comp G X (i, a) (j, c) m) l m) :
    g - fee Q d t X (i, a) ≤ price Q d t X (fun τ ↦ chg (d * t) X τ (i, a)) (j, c) +
      price Q d t X (acc d t X (fun τ ↦ chg (d * t) X τ (i, a)) (j, c)) (m, q) +
      price Q d t X (fun τ ↦ chg (d * t) X τ (i, a)) (l, z) +
        ev Q (fun τ ↦ (acc d t X (acc d t X (fun τ ↦ chg (d * t) X τ (i, a)) (j, c)) (m, q) τ -
          chg (d * t) X τ (i, a)) * bon (d * t) τ (l, z)) := by
  have h := B.closed
  have hmj : m ≠ j := fun e ↦ h.self_notMem X (j, c) (by rw [hc, e]; simp)
  simp only [duo, off, MoreTransversals.comp, fr, mem_filter, mem_product, mem_univ,
    true_and] at hp
  obtain ⟨⟨⟨⟨z1, z2⟩, z3⟩, ⟨q1, q2⟩, q3⟩, hzq⟩ := hp
  have hY := put h (put h (put h B.mem (bl_eq_empty.1 z1)) (j := m) (c := q)
    (unblocked_update (fun e ↦ hzq e.symm) fun k _ ↦ bl_eq_empty.1 q1 k)) (j := j) (c := c)
    (unblocked_update q3 fun k hk ↦ by
      by_cases e : k = l
      · subst e; simpa using z3
      · rw [update_of_ne e]; exact not_adj_of_bl hc.subset (by simpa using hk))
  have h1 := B.pay4 (a := a) (v := (j, c)) (w := (m, q)) (z := (l, z)) hj hm hmj hl hjl.symm
    hml.symm (put h hY (unblocked_update huc fun k hk ↦ by
      by_cases e : k = m
      · subst e; simpa using q2
      rw [update_of_ne e]
      by_cases e : k = l
      · subst e; simpa using z2
      · rw [update_of_ne e]
        exact not_adj_of_bl hu (by simp [hk, e])))
  refine (sub_le_sub_right h1 _).trans (le_of_eq ?_)
  rw [sub_eq_iff_eq_add]
  simp only [price, fee, ← ev_add]
  congr 1
  funext τ
  simp only [acc, fac]
  ring

/-- **The average contribution of one label.** -/
theorem dom_pt (B : Base G d F X Q t i g) (hi : i ∈ D) (hj : j ∉ D) (hl : l ∉ D) (hjl : j ≠ l)
    (hu : bl G X (i, a) ⊆ {j, l}) (σ : Bool) (c : κ) :
    Dom (g - fee Q d t X (i, a)) (pt G d D X t Q (i, a) σ (g - fee Q d t X (i, a)) j l c)
      (bill G Q d t X (i, a) (j, c)) := by
  have h := B.closed
  have hd := h.d_pos
  have ht := B.t0
  have ht1 := B.t1
  have f0 := B.fee0
  have hij : j ≠ i := fun e ↦ hj (e ▸ hi)
  have hil : l ≠ i := fun e ↦ hl (e ▸ hi)
  set A : (ι → κ) → ℝ := fun τ ↦ chg (d * t) X τ (i, a) with hA
  have A0 (τ) : 0 ≤ A τ := chg_nonneg B.s0 _
  set g' := g - fee Q d t X (i, a)
  have p0 := price_nonneg B A0
  have eAf : ev Q A = fee Q d t X (i, a) := rfl
  set o := ev Q (fun τ ↦ A τ * bon (d * t) τ (j, c)) with ho
  have o0 : 0 ≤ o := ev_nonneg B.Q0 fun τ ↦ mul_nonneg (A0 τ) (bon_nonneg B.s0 _)
  have pc : price Q d t X A (j, c) = o + fee Q d t X (j, c) := rfl
  have pas := pass_nonneg (G := G) (d := d) (X := X) ht f0 (j, c)
  have c10 := mul_le_mul_of_nonneg_right (c1_ge (G := G) (X := X) ht (j, c)) (f0 (j, c))
  have ot := mul_nonneg o0 ht
  have ft := mul_nonneg (f0 (j, c)) ht
  have ut := mul_nonneg (f0 (i, a)) ht
  have ot1 := mul_le_mul_of_nonneg_left ht1 o0
  have ft1 := mul_le_mul_of_nonneg_left ht1 (f0 (j, c))
  have bill0 : 0 ≤ bill G Q d t X (i, a) (j, c) := by
    have : bill G Q d t X (i, a) (j, c) = c1 G X t (j, c) * fee Q d t X (j, c) +
      pass G d X t (fee Q d t X) (j, c) + (o * 3 + fee Q d t X (i, a) * (2 * t)) := rfl
    rw [this]
    nlinarith [f0 (j, c)]
  -- the pairs
  let x (z : κ) : ℝ := ev Q (fun τ ↦ (A τ * bon (d * t) τ (j, c) + chg (d * t) X τ (j, c)) *
    bon (d * t) τ (l, z))
  have x0 (z) : 0 ≤ x z := ev_nonneg B.Q0 fun τ ↦ mul_nonneg (add_nonneg
    (mul_nonneg (A0 τ) (bon_nonneg B.s0 _)) (chg_nonneg B.s0 _)) (bon_nonneg B.s0 _)
  have xs : ∑ z, 4 / (d : ℝ) * x z = 4 * ((o + fee Q d t X (j, c)) * t) := by
    have := sum_ev_bon (Q := Q) (t := t) hd
      (fun τ ↦ A τ * bon (d * t) τ (j, c) + chg (d * t) X τ (j, c)) l
    rw [ev_add] at this
    have e : ∑ z, x z / d = (o + fee Q d t X (j, c)) * t := this
    rw [← e, mul_sum]
    exact sum_congr rfl fun z _ ↦ by ring
  let O : Finset κ := off G (fr G X (i, a) l) (j, c) l
  have pairs (hc : bl G X (j, c) ⊆ {l}) (huc : ¬ G.Adj (i, a) (j, c)) :
      Dom g' (fun θ ↦ ∑ z ∈ O, 4 / (d : ℝ) * (if keep σ g' (price Q d t X A (j, c)) θ ∧
        keep (!σ) g' (price Q d t X A (l, z)) θ then 1 else 0))
          (4 * ((o + fee Q d t X (j, c)) * t)) := by
    refine (Dom.sum O fun z hz ↦ (dom_both σ (x0 z)
      (pay_two B hu hij hil hjl hc huc hz)).mul (by positivity : (0 : ℝ) ≤ 4 / d)).mono ?_
      fun _ _ _ ↦ le_rfl
    rw [← xs]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ ↦
      mul_nonneg (by positivity) (x0 z)
  have pairs_eq (θ : ℝ) (hk : keep σ g' (price Q d t X A (j, c)) θ) :
      4 * ((#(off G {z ∈ fr G X (i, a) l | keep (!σ) g' (price Q d t X A (l, z)) θ} (j, c) l) : ℝ) /
        d) = ∑ z ∈ O, 4 / (d : ℝ) * (if keep σ g' (price Q d t X A (j, c)) θ ∧
          keep (!σ) g' (price Q d t X A (l, z)) θ then 1 else 0) := by
    simp only [hk, true_and]
    rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : off G {z ∈ fr G X (i, a) l | keep (!σ) g' (price Q d t X A (l, z)) θ} (j, c) l =
        {z ∈ O | keep (!σ) g' (price Q d t X A (l, z)) θ} := by
      ext z; simp only [O, off, mem_filter]; tauto
    rw [this]
    ring
  have nn (θ : ℝ) : 0 ≤ ∑ z ∈ O, 4 / (d : ℝ) * (if keep σ g' (price Q d t X A (j, c)) θ ∧
          keep (!σ) g' (price Q d t X A (l, z)) θ then (1 : ℝ) else 0) :=
    sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  by_cases hfr : c ∈ fr G X (i, a) j
  · obtain ⟨hc0, huc⟩ := (mem_filter.1 hfr).2
    refine (((dom_dead σ (p0 (j, c))).mul zero_le_two).add
      (pairs (by rw [hc0]; exact empty_subset _) huc)).mono ?_ fun θ h0 h1 ↦ ?_
    · have e : c1 G X t (j, c) = 3 := by simp [c1, hc0]
      have : bill G Q d t X (i, a) (j, c) = c1 G X t (j, c) * fee Q d t X (j, c) +
        pass G d X t (fee Q d t X) (j, c) + (o * 3 + fee Q d t X (i, a) * (2 * t)) := rfl
      rw [this, e, pc]
      linarith [f0 (j, c)]
    · simp only [pt, hfr, if_true]
      by_cases hk : keep σ g' (price Q d t X A (j, c)) θ
      · rw [ite_eq_left hk, ite_eq_left hk, pairs_eq θ hk]
        linarith
      · rw [ite_eq_right hk, ite_eq_right hk]
        linarith [nn θ]
  by_cases hsg : c ∈ sg G D X (i, a) j
  swap
  · refine ⟨fun _ ↦ 0, ⟨by simp, by simpa using bill0⟩, fun θ _ _ ↦ ?_⟩
    simp [pt, hfr, hsg]
  obtain ⟨huc, m, hmD, hm⟩ := (mem_filter.1 hsg).2
  have him : m ≠ i := fun e ↦ hmD (e ▸ hi)
  by_cases hml : m = l
  · subst hml
    refine ((dom_dead σ (p0 (j, c))).add (pairs hm.subset huc)).mono ?_ fun θ h0 h1 ↦ ?_
    · have : bill G Q d t X (i, a) (j, c) = c1 G X t (j, c) * fee Q d t X (j, c) +
        pass G d X t (fee Q d t X) (j, c) + (o * 3 + fee Q d t X (i, a) * (2 * t)) := rfl
      rw [this, pc]
      linarith [f0 (j, c)]
    · simp only [pt, hfr, hsg, if_true, if_false]
      by_cases hk : keep σ g' (price Q d t X A (j, c)) θ
      · rw [ite_eq_left hk, ite_eq_left hk, lost_eq hm, fill_eq hm, ite_eq_left rfl]
        simp only [ne_eq, not_true_eq_false, if_false]
        rw [← pairs_eq θ hk]
        apply le_of_eq
        ring
      · rw [ite_eq_right hk, ite_eq_right hk]
        linarith [nn θ]
  -- three helpers
  set A' := acc d t X A (j, c) with hA'
  have A'0 (τ) : 0 ≤ A' τ := acc_nonneg B.s0 A0 _ τ
  have eA' : ev Q A' = fee Q d t X (i, a) + o + fee Q d t X (j, c) := ev_acc _ _
  have p'0 := price_nonneg B A'0
  let K : Finset κ := MoreTransversals.comp G X (i, a) (j, c) m
  let y (q z : κ) : ℝ := ev Q (fun τ ↦ (acc d t X A' (m, q) τ - A τ) * bon (d * t) τ (l, z))
  have A'' (q τ) : 0 ≤ acc d t X A' (m, q) τ - A τ := by
    have h1 := one_le_fac (τ := τ) B.s0 (j, c)
    have h2 := one_le_fac (τ := τ) B.s0 (m, q)
    have h3 := le_mul_of_one_le_right (A0 τ) h1
    have h4 := le_mul_of_one_le_right (A'0 τ) h2
    have h5 := chg_nonneg (X := X) (τ := τ) B.s0 (j, c)
    have h6 := chg_nonneg (X := X) (τ := τ) B.s0 (m, q)
    have h7 : A' τ = A τ * fac (d * t) τ (j, c) + chg (d * t) X τ (j, c) := rfl
    have h8 : acc d t X A' (m, q) τ = A' τ * fac (d * t) τ (m, q) + chg (d * t) X τ (m, q) := rfl
    linarith
  have y0 (q z) : 0 ≤ y q z := ev_nonneg B.Q0 fun τ ↦ mul_nonneg (A'' q τ) (bon_nonneg B.s0 _)
  let R := ∑ q, fee Q d t X (m, q) / d
  have R0 : 0 ≤ R := sum_nonneg fun q _ ↦ div_nonneg (f0 _) hd.le
  have ys : ∑ p : κ × κ, 2 / (d : ℝ) ^ 2 * y p.2 p.1 =
      2 * t * ((2 + t) * ev Q A' + R - 2 * fee Q d t X (i, a)) := by
    rw [Fintype.sum_prod_type, sum_comm]
    have e1 (q : κ) : ∑ z, 2 / (d : ℝ) ^ 2 * y q z =
        2 * t * ((ev Q (acc d t X A' (m, q)) - fee Q d t X (i, a)) / d) := by
      have := sum_ev_bon (Q := Q) (t := t) hd (fun τ ↦ acc d t X A' (m, q) τ - A τ) l
      have e : ev Q (fun τ ↦ acc d t X A' (m, q) τ - A τ) =
          ev Q (acc d t X A' (m, q)) - fee Q d t X (i, a) := by
        have := ev_add (Q := Q) (fun τ ↦ acc d t X A' (m, q) τ - A τ) A
        simp only [sub_add_cancel] at this
        rw [← eAf]
        have e' : (fun τ ↦ acc d t X A' (m, q) τ) = acc d t X A' (m, q) := rfl
        rw [e'] at this
        linarith
      rw [e] at this
      rw [show 2 * t * ((ev Q (acc d t X A' (m, q)) - fee Q d t X (i, a)) / d) =
        2 / d * ((ev Q (acc d t X A' (m, q)) - fee Q d t X (i, a)) * t) by ring, ← this, mul_sum]
      exact sum_congr rfl fun z _ ↦ by simp only [y]; ring
    simp only [e1]
    rw [← mul_sum]
    congr 1
    have o1 := sum_one h
    have e3 (r : ℝ) : ∑ _q : κ, r / (d : ℝ) = r * 2 := by
      rw [← o1, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    have e2 := sum_ev_bon (Q := Q) (t := t) hd A' m
    simp only [ev_acc, sub_div, add_div, sum_sub_distrib, sum_add_distrib, e3, e2]
    simp only [R]
    ring
  have d1 : Dom g' (fun θ ↦ ∑ q, 1 / (d : ℝ) * (if keep σ g' (price Q d t X A (j, c)) θ ∧
      ¬ keep σ g' (price Q d t X A (j, c) + price Q d t X A' (m, q)) θ then 1 else 0))
        (∑ q, 1 / (d : ℝ) * price Q d t X A' (m, q)) :=
    Dom.sum _ fun q _ ↦ (dom_rem σ (p'0 _)).mul (by positivity)
  have d2 : Dom g' (fun θ ↦ ∑ p ∈ duo G O K l m, 2 / (d : ℝ) ^ 2 *
      (if keep σ g' (price Q d t X A (j, c) + price Q d t X A' (m, p.2)) θ ∧
        keep (!σ) g' (price Q d t X A (l, p.1)) θ then 1 else 0))
          (2 * t * ((2 + t) * ev Q A' + R - 2 * fee Q d t X (i, a))) := by
    refine (Dom.sum _ fun p hp ↦ (dom_both σ (y0 p.2 p.1)
      (pay_three B hu hij hil him hjl hml hm huc hp)).mul
        (by positivity : (0 : ℝ) ≤ 2 / d ^ 2)).mono ?_ fun _ _ _ ↦ le_rfl
    rw [← ys]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ ↦
      mul_nonneg (by positivity) (y0 _ _)
  rw [sum_price hd] at d1
  refine ((dom_dead σ (p0 (j, c))).add (d1.add d2)).mono ?_ fun θ h0 h1 ↦ ?_
  · have e : bill G Q d t X (i, a) (j, c) = c1 G X t (j, c) * fee Q d t X (j, c) +
        pass G d X t (fee Q d t X) (j, c) + (o * 3 + fee Q d t X (i, a) * (2 * t)) := rfl
    have e2 : 2 * R ≤ pass G d X t (fee Q d t X) (j, c) := by
      rw [pass, up_one hm, mul_sum]
      refine sum_le_sum fun q _ ↦ ?_
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hd.le
      linarith [mul_le_mul_of_nonneg_right (c2_ge (G := G) (X := X) ht (m, q)) (f0 (m, q)),
        up_nonneg (G := G) (d := d) (X := X) f0 (m, q)]
    rw [e, pc, eA']
    have R1 := mul_le_mul_of_nonneg_left ht1 R0
    have t2 : t * t ≤ 3 / 50 * t := mul_le_mul_of_nonneg_right ht1 ht
    have w1 := mul_le_mul_of_nonneg_left t2 o0
    have w2 := mul_le_mul_of_nonneg_left t2 (f0 (j, c))
    have w3 := mul_le_mul_of_nonneg_left t2 (f0 (i, a))
    linarith [f0 (j, c)]
  · simp only [pt, hfr, hsg, if_true, if_false]
    have n1 : 0 ≤ ∑ q, 1 / (d : ℝ) * (if keep σ g' (price Q d t X A (j, c)) θ ∧
        ¬ keep σ g' (price Q d t X A (j, c) + price Q d t X A' (m, q)) θ then (1 : ℝ) else 0) :=
      sum_nonneg fun q _ ↦ mul_nonneg (by positivity) (by split_ifs <;> norm_num)
    have n2 : 0 ≤ ∑ p ∈ duo G O K l m, 2 / (d : ℝ) ^ 2 *
        (if keep σ g' (price Q d t X A (j, c) + price Q d t X A' (m, p.2)) θ ∧
          keep (!σ) g' (price Q d t X A (l, p.1)) θ then (1 : ℝ) else 0) :=
      sum_nonneg fun q _ ↦ mul_nonneg (by positivity) (by split_ifs <;> norm_num)
    by_cases hk : keep σ g' (price Q d t X A (j, c)) θ
    swap
    · rw [ite_eq_right hk, ite_eq_right hk]
      linarith
    rw [ite_eq_left hk, ite_eq_left hk, zero_add, lost_eq hm, fill_eq hm, ite_eq_left hml,
      ite_eq_right hml]
    refine add_le_add ?_ ?_
    · simp only [hk, true_and]
      rw [← mul_sum, one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hd.le
      have e1 : (#K : ℝ) = #{q ∈ K | keep σ g' (price Q d t X A (j, c) +
          price Q d t X A' (m, q)) θ} + #{q ∈ K | ¬ keep σ g' (price Q d t X A (j, c) +
            price Q d t X A' (m, q)) θ} := by
        exact_mod_cast (card_filter_add_card_filter_not (s := K) _).symm
      have e2 : (#{q ∈ K | ¬ keep σ g' (price Q d t X A (j, c) + price Q d t X A' (m, q)) θ} : ℝ) ≤
          ∑ q, if ¬ keep σ g' (price Q d t X A (j, c) + price Q d t X A' (m, q)) θ
            then (1 : ℝ) else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ K))
      linarith
    · rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
        show ∀ r : ℝ, 2 * (r / (d : ℝ) ^ 2) = 2 / (d : ℝ) ^ 2 * r by intro r; ring]
      refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card fun p hp ↦ ?_))
        (by positivity)
      simp only [duo, off, O, K, mem_filter, mem_product] at hp ⊢
      tauto

end

end Helpers

module

public import Transversals.LoadMoment

/-!
# Selection: few conflicts and bounded loads at once

A conditional local lemma for two kinds of events in a uniform product space: rare events that
involve one or two coordinates, and sums of small nonnegative terms that exceed their mean by a
margin. It counts the assignments that avoid all of them. The colouring of the rows, the choice of
a batch and the sampling step are three applications.
-/

namespace AverageDegree
open Finset Real Transversals.Batch
open scoped Classical
@[expose] public noncomputable section

/-- Membership in a filter, for any instance that decides the predicate. -/
theorem of_mem_filter {β : Type} {p : β → Prop} {inst : DecidablePred p} {s : Finset β} {x : β}
    (h : x ∈ @filter β p inst s) : p x := (mem_filter.mp h).2

private theorem one_sub_sum_le_prod {κ : Type} (A : Finset κ) (x : κ → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e < 1) :
    1 - ∑ e ∈ A, x e ≤ ∏ e ∈ A, (1 - x e) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert e A he ih =>
    rw [sum_insert he, prod_insert he]
    have hn := sum_nonneg (s := A) (fun j _ => (hx j).1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hx e).2.le))
    linarith only [mul_nonneg (hx e).1 hn]

theorem exp_neg_le_one_sub_half {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : exp (-h) ≤ 1 - h / 2 := by
  have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp h) (exp_pos (-h)).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h2
  nlinarith only [h2, h0, h1, mul_nonneg h0 (sub_nonneg.mpr h1)]

/-- From conditional tests to a count. Events with empty support carry zero weight. -/
private theorem count_avoid {ι α κ : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] [Fintype κ]
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (B : κ → (ι → α) → Prop) (U : κ → Finset ι) (x : κ → ℝ)
    (hu : ∀ e (u v : ι → α), (∀ i ∈ U e, u i = v i) → (B e u ↔ B e v))
    (hx : ∀ e, 0 ≤ x e ∧ x e < 1) (hzero : ∀ e, ¬(U e).Nonempty → x e = 0)
    (hsum : ∀ i, ∑ e ∈ univ.filter (fun e => i ∈ U e), x e ≤ h / 2)
    (test : ∀ S e, e ∉ S → Control B S h →
      safeAvg B S (fun w => if B e w then 1 else 0) ≤
        x e * safeAvg B S (fun _ => 1)) :
    (Fintype.card α * exp (-h)) ^ Fintype.card ι ≤
      ((univ.filter fun u => ∀ e, ¬ B e u).card : ℝ) := by
  have budget (i : ι) : exp (-h) ≤ ∏ e ∈ univ.filter (fun e => i ∈ U e), (1 - x e) :=
    (exp_neg_le_one_sub_half h0 h1).trans
      ((sub_le_sub_left (hsum i) 1).trans (one_sub_sum_le_prod _ x hx))
  let A := univ.filter fun e => (U e).Nonempty
  have hA : (∏ e ∈ A, (1 - x e)) = ∏ e, (1 - x e) := by
    apply prod_subset (subset_univ A)
    intro e _ he
    have hz := hzero e fun hn => he (mem_filter.mpr ⟨mem_univ e, hn⟩)
    rw [hz, sub_zero]
  have ha := support_budget U x h hx budget univ A (by
    intro e he
    obtain ⟨i, hi⟩ := (mem_filter.mp he).2
    exact ⟨i, mem_univ _, hi⟩)
  rw [hA, card_univ] at ha
  have hb := ha.trans (avoidance_bound B U x h hu hx budget test)
  have hcard : (0 : ℝ) < Fintype.card (ι → α) := by positivity
  simp only [safeAvg, avg, mem_univ, forall_const, sum_boole] at hb
  have hh := (le_div_iff₀ hcard).mp hb
  rw [Fintype.card_fun, Nat.cast_pow, mul_comm, ← neg_mul, mul_comm (-h),
    exp_natCast_mul, ← mul_pow] at hh
  exact hh

private theorem exp_two_le {h : ℝ} (h1 : h ≤ 1) {n : ℕ} (hn : n ≤ 2) :
    exp (h * n) ≤ 8 := by
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have h2 : h * n ≤ 1 + 1 :=
    (mul_le_of_le_one_left (Nat.cast_nonneg n) h1).trans (by linarith)
  have h3 := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le
    (show |(1 / 16 : ℝ)| ≤ 1 by rw [abs_of_pos] <;> norm_num))
  calc _ ≤ exp (1 + 1) := exp_le_exp.mpr h2
    _ = exp (1 / 16) ^ 32 := by rw [← exp_natCast_mul]; norm_num
    _ ≤ (273 / 256) ^ 32 := pow_le_pow_left₀ (exp_pos _).le (by linarith) _
    _ ≤ 8 := by norm_num

private theorem zero_off {ι α : Type} (w : ι → α → ℝ) (i : ι)
    (hi : ¬ ∃ a, w i a ≠ 0) (a : α) : w i a = 0 :=
  by_contra fun hn => hi ⟨a, hn⟩

/-- `Bad e` are events on one or two coordinates with probability at most `p`. The load `w j` has
terms in `[0, L]`, and the threshold `T j` exceeds its mean by the margin `b * D`. If the weights
of the events touching any coordinate add up to at most `h / 2`, then a proportion of at least
`exp (-h)` per coordinate of all assignments avoids all events and keeps all loads bounded. -/
theorem selection {ι α κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] [Fintype κ] [Fintype τ]
    {h p q L D C b z : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (Bad : κ → (ι → α) → Prop) (supp : κ → Finset ι)
    (hsupp : ∀ e, (supp e).Nonempty ∧ (supp e).card ≤ 2)
    (hdep : ∀ e (u v : ι → α), (∀ i ∈ supp e, u i = v i) → (Bad e u ↔ Bad e v))
    (hrisk : ∀ e, avg (fun u => if Bad e u then (1 : ℝ) else 0) ≤ p) (hp : 0 ≤ p) (hp1 : 8 * p < 1)
    (w : τ → ι → α → ℝ) (T : τ → ℝ) (hL : 0 < L) (hw : ∀ j i a, 0 ≤ w j i a ∧ w j i a ≤ L)
    (hD : 0 ≤ D) (hb : 0 ≤ b) (hz : 0 ≤ z) (htune : C * (exp z - 1 - z) ≤ b * z / 2)
    (hmean : ∀ j, exp h * avg (load (w j)) ≤ C * D)
    (hgap : ∀ j, exp h * avg (load (w j)) + b * D ≤ T j)
    (hq : exp (-(b * z / 2) * D / L) ≤ q) (hq1 : q < 1)
    (hsum : ∀ i, 8 * p * (univ.filter fun e => i ∈ supp e).card +
      q * (univ.filter fun j => ∃ a, w j i a ≠ 0).card ≤ h / 2) :
    (Fintype.card α * exp (-h)) ^ Fintype.card ι ≤
      ((univ.filter fun u : ι → α =>
        (∀ e, ¬ Bad e u) ∧ ∀ j, load (w j) u ≤ T j).card : ℝ) := by
  let W := fun j => univ.filter fun i => ∃ a, w j i a ≠ 0
  let B : κ ⊕ τ → (ι → α) → Prop := Sum.elim Bad (fun j u => T j < load (w j) u)
  let U : κ ⊕ τ → Finset ι := Sum.elim supp W
  let x : κ ⊕ τ → ℝ := Sum.elim (fun _ => 8 * p) (fun j => if (W j).Nonempty then q else 0)
  have hq0 : 0 ≤ q := (exp_pos _).le.trans hq
  have hu : ∀ e (u v : ι → α), (∀ i ∈ U e, u i = v i) → (B e u ↔ B e v) := by
    rintro (e | j) u v huv
    · exact hdep e u v huv
    · have hh : load (w j) u = load (w j) v := by
        apply sum_congr rfl
        intro i _
        by_cases hi : ∃ a, w j i a ≠ 0
        · rw [huv i (mem_filter.mpr ⟨mem_univ i, hi⟩)]
        · rw [zero_off (w j) i hi, zero_off (w j) i hi]
      change T j < load (w j) u ↔ T j < load (w j) v
      rw [hh]
  have hx : ∀ e, 0 ≤ x e ∧ x e < 1 := by
    rintro (e | j)
    · exact ⟨mul_nonneg (by norm_num) hp, hp1⟩
    · simp only [x, Sum.elim_inr]
      split
      · exact ⟨hq0, hq1⟩
      · exact ⟨le_rfl, zero_lt_one⟩
  have hzero : ∀ e, ¬ (U e).Nonempty → x e = 0 := by
    rintro (e | j) hn
    · exact (hn (hsupp e).1).elim
    · exact ite_eq_right hn
  have hsum' : ∀ i, ∑ e ∈ univ.filter (fun e => i ∈ U e), x e ≤ h / 2 := by
    intro i
    refine le_trans ?_ (hsum i)
    rw [sum_filter, Fintype.sum_sum_type, ← sum_filter, ← sum_filter]
    refine add_le_add (le_of_eq ?_) ?_
    · change ∑ e ∈ univ.filter (fun e => i ∈ supp e), 8 * p = _
      rw [sum_const, nsmul_eq_mul, mul_comm]
    · have hc : (univ.filter fun j => i ∈ U (Sum.inr j)) =
          univ.filter fun j => ∃ a, w j i a ≠ 0 := by
        ext j; simp [U, W]
      rw [hc, mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun j _ => by
        simp only [x, Sum.elim_inr]; split
        · exact le_rfl
        · exact hq0
  have test : ∀ S e, e ∉ S → Control B S h →
      safeAvg B S (fun u => if B e u then 1 else 0) ≤ x e * safeAvg B S (fun _ => 1) := by
    rintro S (e | j) _ hc
    · have hm := hc (supp e) (fun u => if Bad e u then 1 else 0)
        (fun u => by split <;> simp) (by
          intro u v huv
          simp only [hdep e u v huv])
      apply hm.trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (exp_two_le h1 (hsupp e).2) (hrisk e)
          (avg_nonneg fun u => by split <;> simp) (by norm_num))
        (safeAvg_nonneg _ _ fun _ => zero_le_one)
    · by_cases hj : (W j).Nonempty
      · have hm := hc.load_margin (Sum.inr j) (w j) hL (hw j) hD hz
          (T := T j) (fun _ hbad => hbad) (hmean j) (hgap j) htune
        simp only [x, Sum.elim_inr, ite_eq_left hj]
        exact hm.trans (mul_le_mul_of_nonneg_right hq
          (safeAvg_nonneg _ _ fun _ => zero_le_one))
      · have hT : 0 ≤ T j := le_trans (add_nonneg (mul_nonneg (exp_pos _).le
          (avg_nonneg fun u => sum_nonneg fun i _ => (hw j i (u i)).1)) (by positivity)) (hgap j)
        have hz' (u : ι → α) : load (w j) u = 0 := by
          apply sum_eq_zero
          intro i _
          exact zero_off (w j) i (fun hi => hj ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩) _
        simp [B, x, hj, hz', not_lt.mpr hT, safeAvg]
  have hc := count_avoid h0 h1 B U x hu hx hzero hsum' test
  simpa [B, Sum.forall, not_lt] using hc

/-- Selection with loads only: all of them exceed their means by at most `η * D`. -/
theorem selection_loads {ι α τ : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] [Fintype τ]
    {h q L D M η z : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (w : τ → ι → α → ℝ) (hL : 0 < L) (hw : ∀ j i a, 0 ≤ w j i a ∧ w j i a ≤ L)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hη : 0 ≤ η) (hh : (exp h - 1) * M ≤ η / 2)
    (hz : 0 ≤ z) (htune : (3 * M) * (exp z - 1 - z) ≤ η / 2 * z / 2)
    (hq : exp (-(η / 2 * z / 2) * D / L) ≤ q) (hq1 : q < 1)
    (hmean : ∀ j, avg (load (w j)) ≤ M * D)
    (hsum : ∀ i, q * (univ.filter fun j => ∃ a, w j i a ≠ 0).card ≤ h / 2) :
    (Fintype.card α * exp (-h)) ^ Fintype.card ι ≤
      ((univ.filter fun u : ι → α =>
        ∀ j, load (w j) u ≤ avg (load (w j)) + η * D).card : ℝ) := by
  have hmean0 (j) : 0 ≤ avg (load (w j)) :=
    avg_nonneg fun u => sum_nonneg fun i _ => (hw j i (u i)).1
  have hexp3 : exp h ≤ 3 := by
    have := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le
      (show |h| ≤ 1 by rwa [abs_of_nonneg h0]))
    nlinarith
  have hexp1 : 1 ≤ exp h := one_le_exp h0
  have hMD : 0 ≤ M * D := by positivity
  have := selection (κ := Empty) (p := 0) (C := 3 * M) (b := η / 2) h0 h1
    (fun e _ => e.elim) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    le_rfl (by norm_num) w (fun j => avg (load (w j)) + η * D) hL hw hD (by positivity) hz htune
    (fun j => by nlinarith [hmean j, hmean0 j])
    (fun j => by
      have h5 : (exp h - 1) * avg (load (w j)) ≤ (exp h - 1) * (M * D) :=
        mul_le_mul_of_nonneg_left (hmean j) (by linarith)
      have h6 := mul_le_mul_of_nonneg_right hh hD
      nlinarith) hq hq1 (fun i => by simpa using hsum i)
  simpa using this

end
end AverageDegree

module

public import ShortRows.Start
public import ShortRows.Descent

/-!
# Counting in rows that are too short

The marks for the first transversal and for the stages, with the probabilities of success.
-/

@[expose] public section

namespace ShortRows

open Finset
open scoped Classical

variable {R V : Type*} [Fintype R] [Fintype V] {row : V → R} {adj : V → V → Prop} {d κ : ℕ}

/-- The marking probabilities. -/
noncomputable def chance (d n j : ℕ) : ℝ := rate (2 * d) (markRate n j)

variable [Nonempty R]

theorem chance_nonneg (j : ℕ) : 0 ≤ chance d (Fintype.card R) j :=
  rate_nonneg (by positivity) (zero_le_one.trans (one_le_markRate Fintype.card_pos j))

omit [Nonempty R] in
theorem chance_le_one (j : ℕ) : chance d (Fintype.card R) j ≤ 1 := rate_le_one _ _

omit [Nonempty R] in
theorem Short.two_d_pos (h : Short row adj d κ) : (0 : ℝ) < 2 * d := by
  have := h.hd; positivity

theorem Short.card_le_real (h : Short row adj d κ) :
    (Fintype.card V : ℝ) ≤ 2 * d * Fintype.card R := by exact_mod_cast h.card_le

theorem Short.improves (h : Short row adj d κ) {j : ℕ} (hj : j < Fintype.card R) {Y₀ : Finset V}
    (hY : Full row adj Y₀) : 1 - (3 / 8 : ℝ) ^ (j + 2) ≤ ∑ P : Finset V,
      prob (chance d (Fintype.card R) j) P * (if Improves row adj ∅ 2 j Y₀ P then 1 else 0) := by
  have hfail := (sum_prob_certified_le_exp (adj := adj) (row := row) h.two_d_pos
    h.card_le_real univ Y₀ (one_le_markRate (n := Fintype.card R) (by omega) j) (2 * Fintype.card R)
    (w := (Fintype.card R : ℝ) / 2 ^ (j + 1) * d)).trans (stage_fail h.hd hj)
  refine (sum_prob_not hfail).trans (sum_le_sum fun P _ ↦ mul_le_mul_of_nonneg_left
    (indicator_mono fun hP ↦ ?_) (prob_nonneg (chance_nonneg j) (chance_le_one j) P))
  obtain ⟨Y, hYf, hsub, hfew⟩ := h.stage hY hP
  exact ⟨Y, hYf, hsub, by simpa using hfew⟩

/-- The second marks meet a set of at least `κ` labels with probability of order `κ / d`. -/
theorem Short.hit (h : Short row adj d κ) {W : Finset V} (hW : κ ≤ #W) {j : ℕ}
    (hj : Fintype.card R ≤ j) : 32 / 65 * ((κ : ℝ) / d) ≤
      ∑ P : Finset V, prob (chance d (Fintype.card R) j) P * (if ¬ Disjoint P W then 1 else 0) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast h.hd
  have h1 : ∑ P : Finset V, prob (chance d (Fintype.card R) j) P *
      (if Disjoint P W then 1 else 0) ≤ Real.exp (-(32 * ((κ : ℝ) / d))) := by
    have := sum_prob_subset_disjoint (chance d (Fintype.card R) j) (disjoint_empty_left W)
    rw [card_empty, pow_zero, one_mul] at this
    rw [(sum_congr rfl fun P _ ↦ congrArg _ (if_congr (by simp) rfl rfl)).trans this, chance,
      one_sub_rate_pow, markRate, ite_eq_right (by omega)]
    gcongr
    rw [le_div_iff₀ (by positivity)]
    have e : 32 * ((κ : ℝ) / d) * (2 * d) = 64 * κ := by field_simp; ring
    rw [e]
    have hn : (1 : ℝ) ≤ Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
    have hW' : (κ : ℝ) ≤ #W := by exact_mod_cast hW
    have : (1 : ℝ) ≤ (Fintype.card R : ℝ) ^ 2 := one_le_pow₀ hn
    calc (64 : ℝ) * κ ≤ 64 * 1 * #W := by linarith
      _ ≤ _ := by gcongr
  refine le_trans ?_ (sum_prob_not h1)
  have hκ := h.div_le_two
  set y := (κ : ℝ) / d with hy
  have hy0 : 0 ≤ y := by positivity
  have h4 : Real.exp (-(32 * y)) ≤ 1 / (1 + 32 * y) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (32 * y)])
  have h5 : 1 / (1 + 32 * y) ≤ 1 - 32 / 65 * y := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- **The whole construction succeeds with probability at least `κ / (3 d)`.** -/
theorem Short.succeed (h : Short row adj d κ) : (κ : ℝ) / d / 3 ≤
    mean (chance d (Fintype.card R)) fun ω : Fin (Fintype.card R + 3) → Finset V ↦
      if Descended row adj ∅ 2 ∅ (Fintype.card R) ω then 1 else 0 := by
  set n := Fintype.card R with hn
  have hn0 : 0 < n := Fintype.card_pos
  have p0 : ∀ j, 0 ≤ chance d n j := chance_nonneg
  have p1 : ∀ j, chance d n j ≤ 1 := chance_le_one
  have hy0 : 0 ≤ (κ : ℝ) / d := by positivity
  have hy2 : (κ : ℝ) / d ≤ 2 := h.div_le_two
  have fail : ∀ (G : Finset V) (j : ℕ), n ≤ j → (49 / 50 : ℝ) ≤ ∑ P : Finset V,
      prob (chance d n j) P * (if ¬ Certified row adj G ∅ ∅ (2 * n) (d / 2) P then 1 else 0) := by
    intro G j hj
    have := sum_prob_not ((sum_prob_certified_le_exp (adj := adj) (row := row) h.two_d_pos
      h.card_le_real G ∅ (one_le_markRate hn0 j) (2 * n) (w := (d : ℝ) / 2)).trans
      (first_fail h.hd hn0 hj))
    exact le_trans (by norm_num) this
  have always : ∀ j, (1 : ℝ) ≤ ∑ P : Finset V, prob (chance d n j) P *
      (if True then 1 else 0) := fun j ↦ by simp [sum_prob]
  -- the stages after three given sets of marks
  have rest : ∀ P U Q Y₀ : Finset V, Full row adj Y₀ → (∀ v ∈ Y₀, v ∈ Q ∨ v ∈ U ∪ P) →
      31 / 40 ≤ mean (chance d n) fun ω : Fin n → Finset V ↦ if Descended row adj ∅ 2 ∅ n
        (Fin.snoc (Fin.snoc (Fin.snoc ω Q : Fin (n + 1) → Finset V) U : Fin (n + 2) → Finset V) P :
          Fin (n + 3) → Finset V) then 1 else 0 := by
    intro P U Q Y₀ hY₀ hsub
    have h1 := descend (b := 2) (N := n) p0 p1 (fun j hj Y hY ↦ h.improves hj hY) n le_rfl Y₀ hY₀
    have h2 := sum_stage_fail n
    refine le_trans (by linarith) (h1.trans (mean_mono p0 p1 fun ω ↦ indicator_mono fun hω ↦ ?_))
    exact ((hω.snoc hsub).snoc fun v hv ↦ mem_union.mp hv).snoc fun v hv ↦ .inl hv
  refine le_trans (by nlinarith) (mul_le_mean_succ p0 p1 (s := 32 / 65 * ((κ : ℝ) / d) *
    (49 / 50 * (31 / 40))) (by positivity) (fail univ (n + 2) (by omega)) fun P hP ↦ ?_)
  rcases h.first hP with ⟨Y₀, hY₀, hsub⟩ | ⟨W, hW, hfill⟩
  · -- the first marks suffice
    refine le_trans (by nlinarith) (mul_le_mean_succ p0 p1 (s := 31 / 40) (by norm_num)
      (always (n + 1)) fun U _ ↦ ?_)
    refine le_trans (by norm_num) (mul_le_mean_succ p0 p1 (s := 31 / 40) (by norm_num)
      (always n) fun Q _ ↦ ?_)
    exact rest P U Q Y₀ hY₀ fun v hv ↦ .inr (mem_union_right _ (hsub hv))
  · refine mul_le_mean_succ p0 p1 (by norm_num) (h.hit hW (by omega)) fun U hU ↦ ?_
    obtain ⟨u, huU, huW⟩ := not_disjoint_iff.mp hU
    obtain ⟨G, hG⟩ := hfill u huW
    refine mul_le_mean_succ p0 p1 (by norm_num) (fail G n le_rfl) fun Q hQ ↦ ?_
    obtain ⟨Y₀, hY₀, hsub⟩ := hG Q hQ
    refine rest P U Q Y₀ hY₀ fun v hv ↦ ?_
    rcases hsub v hv with hv | rfl | hv
    exacts [.inr (mem_union_right _ hv), .inr (mem_union_left _ huU), .inl hv]

/-- **Rows that are too short.** There are at least `(κ / d) (d / 14000) ^ n` independent
transversals. -/
theorem Short.count (h : Short row adj d κ) : (κ : ℝ) / d * (d : ℝ) ^ Fintype.card R ≤
    14000 ^ Fintype.card R * #(univ.filter (Full row adj)) := by
  set n := Fintype.card R with hn
  have hn0 : 0 < n := Fintype.card_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast h.hd
  have hq : ∑ i : Fin (n + 3), (1 / 3 : ℝ) ^ (min (i : ℕ) n + 1) * chance d n i ≤ 57 / d := by
    calc _ ≤ ∑ i : Fin (n + 3), (1 / 3 : ℝ) ^ (min (i : ℕ) n + 1) * (markRate n i / (2 * d)) :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (rate_le _ _) (by positivity)
      _ = (∑ i : Fin (n + 3), (1 / 3 : ℝ) ^ (min (i : ℕ) n + 1) * markRate n i) / (2 * d) := by
          rw [sum_div]; exact sum_congr rfl fun i _ ↦ by ring
      _ ≤ 114 / (2 * d) := by gcongr; exact sum_weight_markRate n
      _ = _ := by field_simp; norm_num
  have key := count_of_success (b := 2) chance_nonneg chance_le_one hn.symm (a := 1 / 3)
    (by norm_num) (by norm_num) h.succeed hq le_rfl
  have h34 : ((3 : ℝ) ^ (2 + 2)) ^ n * (1 / 3) ^ (2 * n + 2 * n) = 1 := by
    rw [← pow_mul, show (2 + 2) * n = 2 * n + 2 * n by ring, ← mul_pow]; norm_num
  rw [card_empty, pow_zero, one_mul, Nat.sub_zero] at key
  replace key : (κ : ℝ) / d / 3 ≤ (3 ^ (2 + 2) * (57 / d)) ^ n * #(univ.filter (Full row adj)) := by
    calc (κ : ℝ) / d / 3 = (3 ^ (2 + 2)) ^ n * ((1 / 3) ^ (2 * n + 2 * n) * ((κ : ℝ) / d / 3)) := by
          rw [← mul_assoc, h34, one_mul]
      _ ≤ (3 ^ (2 + 2)) ^ n * ((57 / d) ^ n * #(univ.filter (Full row adj))) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have h3 : (3 : ℝ) ≤ 3 ^ n := le_self_pow₀ (by norm_num) hn0.ne'
  have hdn : (57 / (d : ℝ)) ^ n * d ^ n = 57 ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hd.ne']
  have hC : (3 : ℝ) ^ n * ((3 ^ (2 + 2)) ^ n * 57 ^ n) ≤ 14000 ^ n := by
    rw [← mul_pow, ← mul_pow]; gcongr; norm_num
  generalize #(univ.filter (Full row adj)) = M at key ⊢
  clear_value n
  rw [mul_pow] at key
  calc (κ : ℝ) / d * d ^ n = 3 * ((κ : ℝ) / d / 3) * d ^ n := by ring
    _ ≤ 3 * ((3 ^ (2 + 2)) ^ n * (57 / d) ^ n * M) * d ^ n := by gcongr
    _ = 3 * ((3 ^ (2 + 2)) ^ n * 57 ^ n) * M := by rw [← hdn]; ring
    _ ≤ 3 ^ n * ((3 ^ (2 + 2)) ^ n * 57 ^ n) * M := by gcongr
    _ ≤ _ := by gcongr

end ShortRows

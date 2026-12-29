import Pointwise.LocalLemma
import Pointwise.System

/-!
# Random sublists

`thin` keeps points independently with given probabilities. By the local lemma all numbers of kept
points in a family of sets are close to their means, at the scale `t ^ 3` with deviations `t ^ 2`.
`thin_step` applies this to lists, degrees and local degrees (one step of Proposition 2.8).
-/

set_option linter.unusedSectionVars false

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

/-- a coin with probability `c` for `true` -/
def coin (c : ℝ) (c0 : 0 ≤ c) (c1 : c ≤ 1) : Law Bool where
  w b := if b then c else 1 - c
  nonneg b := by cases b <;> simp [c0, c1]
  total := by simp

lemma coin_E (c : ℝ) (c0 : 0 ≤ c) (c1 : c ≤ 1) (f : Bool → ℝ) :
    (coin c c0 c1).E f = c * f true + (1 - c) * f false := by
  simp [Law.E, coin]

theorem thin {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] (F : κ → Finset V) (p : V → ℝ)
    (p0 : ∀ v, 0 ≤ p v) (p1 : ∀ v, p v ≤ 1) {t c : ℝ} (t5 : 5 ≤ t) (c1 : 1 ≤ c)
    (large : 8 * c * t ^ 6 * Real.exp (-(t / 24)) ≤ 1)
    (card : ∀ k, (#(F k) : ℝ) ≤ 3 * t ^ 3) (inc : ∀ v, (#{k | v ∈ F k} : ℝ) ≤ c * t ^ 3) :
    ∃ ν : Law (V → Bool),
      (∀ ω, ν.w ω ≠ 0 → ∀ k, |∑ v ∈ F k, ind (ω v = true) - ∑ v ∈ F k, p v| ≤ t ^ 2) ∧
      (∀ S : Finset V, ν.E (fun ω => ind (∀ v ∈ S, ω v = true))
        ≤ (1 + 1 / t ^ 3) ^ #S * ∏ v ∈ S, p v) ∧
      ∀ v, p v - 1 / t ^ 3 ≤ ν.E (fun ω => ind (ω v = true)) := by
  let P : V → Law Bool := fun v => coin (p v) (p0 v) (p1 v)
  let y := Real.exp (-(t / 24))
  let q := 1 + 1 / t ^ 3
  -- the probability that the coin at `v` shows `σ`
  let pr : V → Bool → ℝ := fun v σ => if σ then p v else 1 - p v
  have pr0 : ∀ v σ, 0 ≤ pr v σ := fun v σ => by cases σ <;> simp [pr, p0, p1]
  have pr1 : ∀ v σ, pr v σ ≤ 1 := fun v σ => by cases σ <;> simp [pr, p0, p1]
  have prE : ∀ v σ, (P v).E (fun b => ind (b = σ)) = pr v σ := fun v σ => by
    rw [Law.E_ind_eq]; rfl
  let B : κ × Bool → (V → Bool) → Prop := fun k ω =>
    ∑ v ∈ F k.1, pr v k.2 + t ^ 2 ≤ ∑ v ∈ F k.1, ind (ω v = k.2)
  have t0 : 0 < t := by linarith
  have y0 : 0 ≤ y := (Real.exp_pos _).le
  have t6 : 1 ≤ t ^ 6 := one_le_pow₀ (by linarith)
  have t3 : 1 ≤ t ^ 3 := one_le_pow₀ (by linarith)
  have y1 : 2 * (c * t ^ 3) * y ≤ 1 / (4 * t ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    calc _ = 8 * c * t ^ 6 * y := by ring
      _ ≤ 1 := large
  have y2 : y ≤ 1 / 8 := by
    have : 8 * y ≤ 8 * c * t ^ 6 * y := by
      refine mul_le_mul_of_nonneg_right ?_ y0
      nlinarith
    linarith [large]
  have q1 : 1 ≤ q := by
    have : 0 ≤ 1 / t ^ 3 := by positivity
    change 1 ≤ 1 + _; linarith
  have H : Loc P q B (fun k => F k.1) (fun _ => y) := by
    refine ⟨fun k ω ω' h => ?_, fun _ => y0, fun _ => by linarith, q1, fun v => ?_, fun ν hν k => ?_⟩
    · have : ∑ v ∈ F k.1, ind (ω v = k.2) = ∑ v ∈ F k.1, ind (ω' v = k.2) :=
        sum_congr rfl fun v hv => by rw [h v hv]
      change _ ≤ _ ↔ _ ≤ _
      rw [this]
    · have h1 : ∑ _k ∈ univ.filter (fun k : κ × Bool => v ∈ F k.1), y ≤ 1 / (4 * t ^ 3) := by
        refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (inc v) zero_le_two) y0) y1)
        have : univ.filter (fun k : κ × Bool => v ∈ F k.1)
            = (univ.filter fun k => v ∈ F k) ×ˢ (univ : Finset Bool) := by
          ext k; simp
        rw [sum_const, nsmul_eq_mul, this, card_product]
        simp only [card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
        ring
      refine (prod_le_of_sum _ (fun _ _ => y0) (fun _ _ => by linarith) h1).trans ?_
      have h2 : (2 : ℝ) * (1 / (4 * t ^ 3)) = 1 / t ^ 3 / 2 := by field_simp; norm_num
      rw [h2]
      have h3 : 0 ≤ 1 / t ^ 3 := by positivity
      have h4 : 1 / t ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact t3
      have h5 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1 / t ^ 3 / 2)
        (by rw [abs_of_nonneg (by positivity)]; linarith))).2
      change _ ≤ 1 + 1 / t ^ 3
      nlinarith
    · -- Lemma 2.5
      let Z : V → Bool → ℝ := fun v b => if v ∈ F k.1 then ind (b = k.2) else 0
      have e1 : ∀ ω : V → Bool, ∑ v, Z v (ω v) = ∑ v ∈ F k.1, ind (ω v = k.2) := fun ω => by
        simp only [Z]; rw [sum_ite_mem, univ_inter]
      have e2 : ∑ v, (P v).E (Z v) = ∑ v ∈ F k.1, pr v k.2 := by
        rw [← univ_inter (F k.1), ← sum_ite_mem]
        refine sum_congr rfl fun v _ => ?_
        simp only [Z]
        split_ifs with h
        · exact prE v k.2
        · exact (P v).E_const 0
      have hτ : 1 / (12 * t) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h := hν.tail (zero_le_one.trans q1) Z (s := 1) (μ := ∑ v ∈ F k.1, pr v k.2)
        (τ := 1 / (12 * t)) (ϑ := 2 * (1 / (12 * t))) (t ^ 2) one_pos
        (fun v b => by simp only [Z]; split_ifs; exacts [ind_nonneg _, le_rfl])
        (fun v b => by simp only [Z]; split_ifs; exacts [ind_le_one _, zero_le_one])
        e2.le (by positivity) hτ (by
          have h1 : 1 / t ^ 3 * 2 ≤ 1 / (12 * t) := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_pos t0 t0, mul_nonneg t0.le (by nlinarith : 0 ≤ t ^ 2 - 24)]
          have h2 : 0 ≤ 1 / t ^ 3 := by positivity
          change (1 + 1 / t ^ 3) * _ ≤ _
          nlinarith)
      have e3 : (fun ω : V → Bool => ind (B k ω)) = fun ω => ind (∑ v ∈ F k.1, pr v k.2 + t ^ 2
          ≤ ∑ v, Z v (ω v)) := by funext ω; rw [e1]
      rw [e3]
      refine h.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
      have h3 : ∑ v ∈ F k.1, pr v k.2 ≤ 3 * t ^ 3 := by
        refine (sum_le_sum fun v _ => pr1 v k.2).trans ?_
        rw [sum_const, nsmul_eq_mul, mul_one]; exact card k.1
      have h4 : 2 * (1 / (12 * t)) * ∑ v ∈ F k.1, pr v k.2 ≤ t ^ 2 / 2 := by
        calc _ ≤ 2 * (1 / (12 * t)) * (3 * t ^ 3) := by gcongr
          _ = _ := by field_simp; norm_num
      calc t / 24 = 1 / (12 * t) / 1 * (t ^ 2 / 2) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨cond P B univ, fun ω hω k => ?_, fun S => ?_, fun v => ?_⟩
  · have h := (cond_supp (H.pos univ) hω).2
    have h1 := h (k, true) (mem_univ _)
    have h2 := h (k, false) (mem_univ _)
    simp only [B, not_le] at h1 h2
    have e1 : ∑ v ∈ F k, pr v true = ∑ v ∈ F k, p v := rfl
    have e2 : ∑ v ∈ F k, pr v false = #(F k) - ∑ v ∈ F k, p v := by
      change ∑ v ∈ F k, (1 - p v) = _
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    have e3 : ∑ v ∈ F k, ind (ω v = false) = #(F k) - ∑ v ∈ F k, ind (ω v = true) := by
      rw [eq_sub_iff_add_eq, ← sum_add_distrib, card_eq_sum_ones]
      push_cast
      exact sum_congr rfl fun v _ => by cases ω v <;> simp [ind]
    rw [e1] at h1
    rw [e2, e3] at h2
    rw [abs_le]; constructor <;> linarith
  · have h := H.dom univ S (fun ω => ind (∀ v ∈ S, ω v = true)) (fun _ => ind_nonneg _)
      (dep_ind fun ω ω' h => forall₂_congr fun v hv => by rw [h v hv])
    refine h.trans_eq ?_
    congr 1
    have e : (fun ω : V → Bool => ind (∀ v ∈ S, ω v = true))
        = fun ω => ∏ v ∈ S, ind (ω v = true) := funext fun ω => ind_all S _
    rw [e, Law.pi_E_prod P S fun _ b => ind (b = true)]
    exact prod_congr rfl fun v _ => prE v true
  · have h := H.dom univ {v} (fun ω => ind (ω v = false)) (fun _ => ind_nonneg _)
      (dep_single v fun b => ind (b = false))
    rw [Law.pi_E_single P v fun b => ind (b = false), prE, card_singleton, pow_one] at h
    have e : (cond P B univ).E (fun ω => ind (ω v = true))
        = 1 - (cond P B univ).E (fun ω => ind (ω v = false)) := by
      rw [eq_sub_iff_add_eq, ← Law.E_add]
      refine Eq.trans ?_ ((cond P B univ).E_const 1)
      congr 1; funext ω; cases ω v <;> simp [ind]
    rw [e]
    have h1 : pr v false = 1 - p v := rfl
    rw [h1] at h
    have h2 : 0 ≤ 1 / t ^ 3 := by positivity
    have h3 : q * (1 - p v) = (1 - p v) + 1 / t ^ 3 * (1 - p v) := by change (1 + _) * _ = _; ring
    nlinarith [p0 v]

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- the sets whose numbers of kept labels are controlled: lists, neighbourhoods, and neighbourhoods
in one row -/
def fam (G : SimpleGraph (ι × α)) (Λ : ι → Finset α) :
    ι ⊕ (ι × α) ⊕ ((ι × α) × ι) → Finset (ι × α)
  | .inl r => (Λ r).image fun a => (r, a)
  | .inr (.inl u) => univ.filter fun v => conf G Λ u v
  | .inr (.inr u) => univ.filter fun v => conf G Λ u.1 v ∧ v.1 = u.2

lemma fam_card {G : SimpleGraph (ι × α)} {Λ : ι → Finset α} {N : ℝ}
    (card : ∀ r, (#(Λ r) : ℝ) ≤ N) (hdeg : ∀ u, deg G Λ u ≤ N) (k) :
    (#(fam G Λ k) : ℝ) ≤ N := by
  rcases k with r | u | u
  · exact (Nat.cast_le.2 card_image_le).trans (card r)
  · refine le_trans (le_of_eq ?_) (hdeg u)
    rw [deg_card]; unfold fam; congr
  · refine le_trans (le_of_eq ?_) ((ldeg_le_deg u.1 u.2).trans (hdeg u.1))
    rw [ldeg_card]; unfold fam; congr

lemma fam_inc {G : SimpleGraph (ι × α)} {Λ : ι → Finset α} {N : ℝ}
    (hdeg : ∀ u, deg G Λ u ≤ N) (v : ι × α) :
    (#{k | v ∈ fam G Λ k} : ℝ) ≤ 1 + 2 * N := by
  have e : (#{k | v ∈ fam G Λ k} : ℝ) = ∑ r, ind (v ∈ fam G Λ (.inl r))
      + (∑ u, ind (v ∈ fam G Λ (.inr (.inl u))) + ∑ u, ind (v ∈ fam G Λ (.inr (.inr u)))) := by
    rw [← sum_ind, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ r, ind (v ∈ fam G Λ (.inl r)) ≤ 1 := by
    have : ∀ r, ind (v ∈ fam G Λ (.inl r)) ≤ ind (r = v.1) * 1 := fun r => by
      rw [mul_one]
      refine ind_mono fun h => ?_
      obtain ⟨a, _, ha⟩ := mem_image.1 h
      rw [← ha]
    exact (sum_le_sum fun r _ => this r).trans_eq (sum_ind_eq v.1 fun _ => 1)
  have h2 : ∑ u, ind (v ∈ fam G Λ (.inr (.inl u))) = deg G Λ v := by
    refine sum_congr rfl fun u _ => ind_congr ?_
    simp only [fam, mem_filter, mem_univ, true_and]; exact conf_comm
  have h3 : ∑ u, ind (v ∈ fam G Λ (.inr (.inr u))) = deg G Λ v := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single v.1]
    · refine ind_congr ?_
      simp only [fam, mem_filter, mem_univ, true_and, and_true]; exact conf_comm
    · intro r _ hr
      refine ind_false fun h => hr ?_
      exact ((mem_filter.1 h).2.2).symm
    · exact fun h => absurd (mem_univ _) h
  rw [e, h2, h3]
  linarith [hdeg v]

/-- the labels of `Λ` that are kept -/
def kept (Λ : ι → Finset α) (ω : ι × α → Bool) (r : ι) : Finset α :=
  (Λ r).filter fun a => ω (r, a) = true

lemma mem_kept {Λ : ι → Finset α} {ω : ι × α → Bool} {r : ι} {a : α} (ha : a ∈ Λ r) :
    a ∈ kept Λ ω r ↔ ω (r, a) = true := by simp [kept, ha]

lemma conf_kept (G : SimpleGraph (ι × α)) (Λ : ι → Finset α) (ω : ι × α → Bool) (u v : ι × α) :
    ind (conf G (kept Λ ω) u v) ≤ ind (conf G Λ u v) * ind (ω v = true) := by
  rw [← ind_and]
  exact ind_mono fun h => ⟨conf_mono (fun r => filter_subset _ _) h, (mem_filter.1 h.2.1).2⟩

lemma kept_bounds (G : SimpleGraph (ι × α)) (Λ : ι → Finset α) (p : ι × α → ℝ) (w : ℝ)
    (ω : ι × α → Bool)
    (h : ∀ k, |∑ v ∈ fam G Λ k, ind (ω v = true) - ∑ v ∈ fam G Λ k, p v| ≤ w) :
    (∀ r, |(#(kept Λ ω r) : ℝ) - ∑ a ∈ Λ r, p (r, a)| ≤ w) ∧
      (∀ u, deg G (kept Λ ω) u ≤ ∑ v, ind (conf G Λ u v) * p v + w) ∧
      ∀ u r, ldeg G (kept Λ ω) u r ≤ ∑ b, ind (conf G Λ u (r, b)) * p (r, b) + w := by
  have inj : ∀ r : ι, Set.InjOn (fun a : α => (r, a)) (Λ r : Set α) :=
    fun r a _ b _ h => (Prod.ext_iff.1 h).2
  refine ⟨fun r => ?_, fun u => ?_, fun u r => ?_⟩
  · have h5 := h (.inl r)
    simp only [fam] at h5
    rw [sum_image (inj r), sum_image (inj r)] at h5
    have : (#(kept Λ ω r) : ℝ) = ∑ a ∈ Λ r, ind (ω (r, a) = true) := by
      unfold ind kept; rw [← sum_boole]; exact sum_congr rfl fun a _ => by congr
    rw [this]; exact h5
  · have h5 := (abs_le.1 (h (.inr (.inl u)))).2
    simp only [fam] at h5
    rw [sum_filter, sum_filter] at h5
    have e1 : ∀ f : ι × α → ℝ, ∑ v, ind (conf G Λ u v) * f v
        = ∑ v, if conf G Λ u v then f v else 0 := fun f =>
      sum_congr rfl fun v _ => by unfold ind; split_ifs <;> simp
    have h6 : deg G (kept Λ ω) u ≤ ∑ v, ind (conf G Λ u v) * ind (ω v = true) :=
      sum_le_sum fun v _ => conf_kept G Λ ω u v
    rw [e1] at h6 ⊢
    linarith
  · have h5 := (abs_le.1 (h (.inr (.inr (u, r))))).2
    simp only [fam] at h5
    have e1 : ∀ f : ι × α → ℝ, ∑ v with conf G Λ u v ∧ v.1 = r, f v
        = ∑ b, ind (conf G Λ u (r, b)) * f (r, b) := fun f => by
      rw [sum_filter, Fintype.sum_prod_type, sum_eq_single r]
      · refine sum_congr rfl fun b _ => ?_
        unfold ind; simp
      · exact fun r' _ hr => sum_eq_zero fun b _ => ite_eq_right fun h => hr h.2
      · exact fun h => absurd (mem_univ _) h
    rw [e1 p, e1 fun v => ind (ω v = true)] at h5
    have h6 : ldeg G (kept Λ ω) u r ≤ ∑ b, ind (conf G Λ u (r, b)) * ind (ω (r, b) = true) :=
      sum_le_sum fun b _ => conf_kept G Λ ω u (r, b)
    linarith

/-- One random step for lists. -/
theorem thin_step (G : SimpleGraph (ι × α)) (Λ : ι → Finset α) (p : ι × α → ℝ)
    (p0 : ∀ v, 0 ≤ p v) (p1 : ∀ v, p v ≤ 1) {t : ℝ} (t5 : 5 ≤ t)
    (large : 56 * t ^ 6 * Real.exp (-(t / 24)) ≤ 1)
    (card : ∀ r, (#(Λ r) : ℝ) ≤ 3 * t ^ 3) (hdeg : ∀ u, deg G Λ u ≤ 3 * t ^ 3) :
    ∃ ν : Law (ι → Finset α),
      (∀ Λ', ν.w Λ' ≠ 0 → (∀ r, Λ' r ⊆ Λ r) ∧
        (∀ r, |(#(Λ' r) : ℝ) - ∑ a ∈ Λ r, p (r, a)| ≤ t ^ 2) ∧
        (∀ u, deg G Λ' u ≤ ∑ v, ind (conf G Λ u v) * p v + t ^ 2) ∧
        ∀ u r, ldeg G Λ' u r ≤ ∑ b, ind (conf G Λ u (r, b)) * p (r, b) + t ^ 2) ∧
      (∀ (S : Finset ι) (z : ι → α), (∀ r ∈ S, z r ∈ Λ r) →
        ν.E (fun Λ' => ind (∀ r ∈ S, z r ∈ Λ' r)) ≤ (1 + 1 / t ^ 3) ^ #S * ∏ r ∈ S, p (r, z r)) ∧
      ∀ r, ∀ a ∈ Λ r, p (r, a) - 1 / t ^ 3 ≤ ν.E (fun Λ' => ind (a ∈ Λ' r)) := by
  have t3 : 1 ≤ t ^ 3 := one_le_pow₀ (by linarith)
  have large' : 8 * (7 : ℝ) * t ^ 6 * Real.exp (-(t / 24)) ≤ 1 := by
    rw [show (8 : ℝ) * 7 = 56 by norm_num]; exact large
  have inc : ∀ v, (#{k | v ∈ fam G Λ k} : ℝ) ≤ 7 * t ^ 3 := fun v =>
    (fam_inc hdeg v).trans (by linarith)
  obtain ⟨ν, h1, h2, h3⟩ := thin (fam G Λ) p p0 p1 t5 (c := 7) (by norm_num) large'
    (fam_card card hdeg) (fun v => by convert inc v)
  refine ⟨ν.map (kept Λ), fun Λ' hΛ => ?_, fun S z hz => ?_, fun r a ha => ?_⟩
  · obtain ⟨ω, hω, rfl⟩ := ν.map_supp hΛ
    exact ⟨fun r => filter_subset _ _, kept_bounds G Λ p _ ω (h1 ω hω)⟩
  · rw [Law.map_E]
    have injS : Set.InjOn (fun r => (r, z r)) (S : Set ι) := fun r _ r' _ h => (Prod.ext_iff.1 h).1
    have h4 := h2 (S.image fun r => (r, z r))
    rw [card_image_of_injOn injS, prod_image injS] at h4
    refine le_trans (le_of_eq ?_) h4
    congr 1; funext ω
    refine ind_congr ?_
    rw [forall_mem_image]
    exact forall₂_congr fun r hr => mem_kept (hz r hr)
  · rw [Law.map_E]
    refine (h3 (r, a)).trans_eq ?_
    congr 1; funext ω
    exact ind_congr (mem_kept ha).symm

end
end Pointwise

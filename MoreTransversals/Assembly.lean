module

public import MoreTransversals.TiltBound

@[expose] public section

/-!
# From the start to the count

The weight is the indicator of the closed family `F`. Between two values of the parameter the least
potential grows at most by the `n`-th power of a rational number. For large values the potential of
a member is at least its own term. The bound at the start and the rule with three helpers are
hypotheses.
-/

namespace Potential

open Finset Function Filter Topology
open ConstantTen (Closed)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)} {X : ι → κ}

/-- The indicator of the family. -/
noncomputable def ind (F : Finset (ι → κ)) (τ : ι → κ) : ℝ := if τ ∈ F then 1 else 0

omit [Fintype κ] in
theorem ind_nonneg (τ : ι → κ) : 0 ≤ ind F τ := by unfold ind; split_ifs <;> norm_num

theorem sum_ind : ∑ τ, ind F τ = #F := by simp [ind]

/-- The own term of a member. -/
theorem pow_le_pot {s : ℝ} (hs : 0 ≤ s) (hX : X ∈ F) :
    s ^ Fintype.card ι ≤ pot (ind F) s univ X := by
  have h1 : ind F X * agr s univ X X ≤ pot (ind F) s univ X :=
    single_le_sum (f := fun τ ↦ ind F τ * agr s univ X τ)
      (fun τ _ ↦ mul_nonneg (ind_nonneg τ) (agr_nonneg hs)) (mem_univ X)
  have h2 : ind F X * agr s univ X X = (1 + s) ^ Fintype.card ι := by simp [ind, hX, agr]
  rw [h2] at h1
  exact (pow_le_pow_left₀ hs (by linarith) _).trans h1

/-- The root of a step. -/
theorem root_step {x y c A B : ℝ} {k n : ℕ} (hk : k ≠ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hA : 0 < A) (hB : 0 ≤ B) (h : x ^ k * A ^ n ≤ y ^ k * B ^ n) (hAB : B ≤ c ^ k * A) :
    x ≤ c ^ n * y := by
  refine (pow_le_pow_iff_left₀ hx (by positivity) hk).1 ?_
  refine le_of_mul_le_mul_right ?_ (pow_pos hA n)
  calc
    _ ≤ y ^ k * B ^ n := h
    _ ≤ y ^ k * (c ^ k * A) ^ n := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k n]; ring

section

variable (h : Closed G d F) (hn : 1 ≤ Fintype.card ι)
include h hn

/-- The step with the rule for three helpers. -/
theorem least_flat {Q : (ι → κ) → ℝ} (hQ : ∀ τ, 0 ≤ Q τ)
    (three : ∀ X, ∀ s : ℝ, 0 ≤ s → 4 * Fintype.card ι * d * pot Q s univ X ≤
      (5 * d + 37 / 3 * s) * ∑ i, pot Q s (univ.erase i) X)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hX : X ∈ F) :
    ∃ Y ∈ F, pot Q b univ Y ^ 5 * (a * (5 * d + 37 / 3 * a) ^ 4) ^ Fintype.card ι ≤
      pot Q a univ X ^ 5 * (b * (5 * d + 37 / 3 * b) ^ 4) ^ Fintype.card ι := by
  have hd := h.d_pos
  refine least_ratio (P := fun s ↦ s * (5 * d + 37 / 3 * s) ^ 4)
    (P' := fun s ↦ (5 * d + 37 / 3 * s) ^ 3 * (5 * d + 185 / 3 * s)) (by norm_num) hn hQ
    ha hab (fun s hs ↦ ?_) (fun s _ ↦ ?_) (fun s hs X _ _ ↦ ?_) hX
  · have : 0 < s := ha.trans_le hs.1
    positivity
  · convert (hasDerivAt_id' s).fun_mul
      ((((hasDerivAt_id' s).const_mul (37 / 3)).const_add (5 * (d : ℝ))).fun_pow 4) using 1
    norm_num
    ring
  · have hs0 : 0 < s := ha.trans_le hs.1
    have h2 := mul_le_mul_of_nonneg_left (three X s hs0.le)
      (by positivity : 0 ≤ 5 * (s * (5 * d + 37 / 3 * s) ^ 3))
    push_cast
    linarith

/-- The bound for large parameters. -/
theorem large (hX : X ∈ F) :
    (182857 / 100000 * d : ℝ) ^ Fintype.card ι ≤ pot (ind F) d univ X := by
  have hd := h.d_pos
  set n := Fintype.card ι
  set V := pot (ind F) d univ X
  have hV : 0 ≤ V := pot_nonneg ind_nonneg hd.le
  have step (b : ℝ) (hb : d ≤ b) : (125 * d ^ 8 : ℝ) ^ n ≤
      V ^ 8 * ((2 * d / b + 1) ^ 3 * (2 / 3 * d / b + 1) ^ 3) ^ n := by
    have hb0 : 0 < b := hd.trans_le hb
    obtain ⟨Y, hY, h1⟩ := least_high h hn (ind_nonneg (F := F)) hd hb hX le_rfl
    have h2 : (b ^ n) ^ 8 * (d ^ 2 * (2 * d + d) ^ 3 * (2 * d + 3 * d) ^ 3 : ℝ) ^ n ≤
        V ^ 8 * (b ^ 2 * (2 * d + b) ^ 3 * (2 * d + 3 * b) ^ 3) ^ n := by
      refine le_trans ?_ h1
      gcongr
      exact pow_le_pot hb0.le hY
    have e1 : (d ^ 2 * (2 * d + d) ^ 3 * (2 * d + 3 * d) ^ 3 : ℝ) ^ n =
        27 ^ n * (125 * d ^ 8) ^ n := by
      rw [← mul_pow]; congr 1; ring
    have e2 : (b ^ 2 * (2 * d + b) ^ 3 * (2 * d + 3 * b) ^ 3) ^ n =
        (b ^ n) ^ 8 * 27 ^ n * ((2 * d / b + 1) ^ 3 * (2 / 3 * d / b + 1) ^ 3) ^ n := by
      rw [← pow_mul, mul_comm n 8, pow_mul, ← mul_pow, ← mul_pow]
      congr 1
      field_simp
      ring
    rw [e1, e2] at h2
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (b ^ n) ^ 8 * 27 ^ n)
    linarith
  have lim : Tendsto (fun b : ℝ ↦ V ^ 8 * ((2 * d / b + 1) ^ 3 * (2 / 3 * d / b + 1) ^ 3) ^ n)
      atTop (𝓝 (V ^ 8)) := by
    have t (x : ℝ) : Tendsto (fun b : ℝ ↦ x / b + 1) atTop (𝓝 1) := by
      simpa using (tendsto_id.const_div_atTop x).add_const 1
    simpa using ((((t (2 * d)).pow 3).mul ((t (2 / 3 * d)).pow 3)).pow n).const_mul (V ^ 8)
  have fin : (125 * d ^ 8 : ℝ) ^ n ≤ V ^ 8 := ge_of_tendsto lim (eventually_atTop.2 ⟨d, step⟩)
  refine (pow_le_pow_iff_left₀ (by positivity) hV (by norm_num : 8 ≠ 0)).1 (le_trans ?_ fin)
  rw [← pow_mul, mul_comm n 8, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  rw [mul_pow]
  gcongr
  norm_num

/-- From `2 d / 7` to infinity, with one and two helpers. -/
theorem from_two_sevenths (hX : X ∈ F) :
    (182857 / 100000 * d : ℝ) ^ Fintype.card ι ≤
      (188541 / 100000) ^ Fintype.card ι * pot (ind F) (d * (2 / 7)) univ X := by
  have hd := h.d_pos
  have hQ := ind_nonneg (F := F)
  obtain ⟨W, hW, h2⟩ := least_mid h hn hQ (by positivity : (0 : ℝ) < d * (2 / 7))
    (by linarith : (d * (2 / 7) : ℝ) ≤ d) hX le_rfl
  have r2 := root_step (c := 188541 / 100000) (by norm_num) (pot_nonneg hQ hd.le)
    (pot_nonneg hQ (by positivity)) (by norm_num) (by positivity) (by positivity) h2 (by
      have e1 : (d : ℝ) ^ 3 * (2 * d + d) ^ 3 * (d + d) ^ 4 = (d : ℝ) ^ 10 * 432 := by ring
      have e2 : (188541 / 100000 : ℝ) ^ 10 *
          ((d * (2 / 7)) ^ 3 * (2 * d + d * (2 / 7)) ^ 3 * (d + d * (2 / 7)) ^ 4) =
        (d : ℝ) ^ 10 * ((188541 / 100000) ^ 10 * ((2 / 7) ^ 3 * (16 / 7) ^ 3 * (9 / 7) ^ 4)) := by
        ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  exact (large h hn hW).trans r2

/-- From `d / 13` to infinity, with one and two helpers. -/
theorem from_thirteenth (hX : X ∈ F) :
    (182857 / 100000 * d : ℝ) ^ Fintype.card ι ≤
      (188541 / 100000 * (161321 / 100000)) ^ Fintype.card ι *
        pot (ind F) (d * (1 / 13)) univ X := by
  have hd := h.d_pos
  have hQ := ind_nonneg (F := F)
  obtain ⟨Y, hY, h1⟩ := least_low h hn hQ (by positivity : (0 : ℝ) < d * (1 / 13))
    (by linarith : (d * (1 / 13) : ℝ) ≤ d * (2 / 7)) hX (by linarith)
  have p (s : ℝ) (hs : 0 ≤ s) (Z : ι → κ) : 0 ≤ pot (ind F) s univ Z := pot_nonneg hQ hs
  have r1 := root_step (c := 161321 / 100000) (by norm_num) (p _ (by positivity) Y)
    (p _ (by positivity) X) (by norm_num) (by positivity) (by positivity) h1 (by
      have e1 : (d * (2 / 7)) ^ 2 * (2 * d + d * (2 / 7)) ^ 2 * (d + d * (2 / 7)) ^ 3 =
        (d : ℝ) ^ 7 * ((2 / 7) ^ 2 * (16 / 7) ^ 2 * (9 / 7) ^ 3) := by ring
      have e2 : (161321 / 100000 : ℝ) ^ 7 *
          ((d * (1 / 13)) ^ 2 * (2 * d + d * (1 / 13)) ^ 2 * (d + d * (1 / 13)) ^ 3) =
        (d : ℝ) ^ 7 * ((161321 / 100000) ^ 7 * ((1 / 13) ^ 2 * (27 / 13) ^ 2 * (14 / 13) ^ 3)) := by
        ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  calc
    _ ≤ _ := from_two_sevenths h hn hY
    _ ≤ (188541 / 100000) ^ Fintype.card ι * ((161321 / 100000) ^ Fintype.card ι *
        pot (ind F) (d * (1 / 13)) univ X) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- **The assembly.** A bound at `d * t` for the least potential, the rule for three helpers up to
`d / 13` and the rules for one and two helpers from there. -/
theorem count_of_start {t c K M C : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 13) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hM : 0 ≤ M)
    (three : ∀ X, ∀ s : ℝ, 0 ≤ s → 4 * Fintype.card ι * d * pot (ind F) s univ X ≤
      (5 * d + 37 / 3 * s) * ∑ i, pot (ind F) s (univ.erase i) X)
    (hct : 1 / 13 * (5 + 37 / 3 * (1 / 13)) ^ 4 ≤ c ^ 5 * (t * (5 + 37 / 3 * t) ^ 4))
    (start : ∃ X ∈ F, pot (ind F) (d * t) univ X ≤ K * (M ^ Fintype.card ι * #F))
    (hC : 188541 / 100000 * (161321 / 100000) * c * M ≤ C * (182857 / 100000)) :
    (d : ℝ) ^ Fintype.card ι ≤ K * (C ^ Fintype.card ι * #F) := by
  have hd := h.d_pos
  have hQ := ind_nonneg (F := F)
  set n := Fintype.card ι
  obtain ⟨X, hX, h0⟩ := start
  obtain ⟨Y, hY, h1⟩ := least_flat h hn hQ three (by positivity : (0 : ℝ) < d * t)
    (by gcongr : d * t ≤ d * (1 / 13)) hX
  have r := root_step (c := c) (by norm_num) (pot_nonneg hQ (by positivity))
    (pot_nonneg hQ (by positivity)) hc (by positivity) (by positivity) h1 (by
      have e1 : (d * (1 / 13)) * (5 * d + 37 / 3 * (d * (1 / 13))) ^ 4 =
        (d : ℝ) ^ 5 * (1 / 13 * (5 + 37 / 3 * (1 / 13)) ^ 4) := by ring
      have e2 : c ^ 5 * ((d * t) * (5 * d + 37 / 3 * (d * t)) ^ 4) =
        (d : ℝ) ^ 5 * (c ^ 5 * (t * (5 + 37 / 3 * t) ^ 4)) := by ring
      rw [e1, e2]
      gcongr)
  have h2 := from_thirteenth h hn hY
  have h3 : (182857 / 100000 * d : ℝ) ^ n ≤ K * ((C * (182857 / 100000)) ^ n * #F) := by
    calc
      _ ≤ _ := h2
      _ ≤ (188541 / 100000 * (161321 / 100000)) ^ n * (c ^ n * (K * (M ^ n * #F))) := by
        gcongr
        exact r.trans (by gcongr)
      _ = K * ((188541 / 100000 * (161321 / 100000) * c * M) ^ n * #F) := by
        simp only [mul_pow]; ring
      _ ≤ _ := by gcongr
  rw [mul_pow, mul_pow] at h3
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (182857 / 100000) ^ n)
  linarith

end

end Potential

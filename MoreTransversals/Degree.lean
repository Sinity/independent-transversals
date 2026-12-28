module

public import MoreTransversals.Rule
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# A bound for every single degree

For a word `T` let `W θ` be the sum of `θ ^ A` over the members of the family, where `A` is the
number of rows in which a member agrees with `T`. So `W 1` is the number of members. The steps with
up to three helpers that change the label of the root bound the derivative of `log W`. This bound
holds for all numbers of rows and needs no random start. For larger `θ` the inequalities for a
member with least potential take over.
-/

namespace MoreTransversals

open Finset Function
open ConstantTen (Closed)
open Potential (pot agr ind)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}

/-- The rows in which `X` agrees with `T`. -/
def same (T X : ι → κ) : Finset ι := {i | T i = X i}

/-- The members of `F`, weighted by powers of `θ`. -/
noncomputable def weight (F : Finset (ι → κ)) (T : ι → κ) (θ : ℝ) : ℝ :=
  ∑ X ∈ F, θ ^ #(same T X)

omit [Fintype κ] in
theorem pot_eq_weight [Fintype κ] (T : ι → κ) (s : ℝ) :
    pot (ind F) s univ T = weight F T (1 + s) := by
  have e (X : ι → κ) : agr s univ T X = (1 + s) ^ #(same T X) := by
    rw [agr, prod_ite, prod_const, prod_const_one, mul_one, same]
  simp only [pot, e, weight, ind, ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

/-- **The rule with three helpers**, for the exact sets of agreement. -/
theorem degree_rule (h : Closed G d F) (T : ι → κ) {θ : ℝ} (hθ : 1 ≤ θ) :
    ∑ X ∈ F, θ ^ #(same T X) * ((5 * d - 4) * #(same T X) - Fintype.card ι * d) ≤
      37 / 3 * θ * ∑ Y ∈ F, θ ^ #(same T Y) * (Fintype.card ι - #(same T Y)) := by
  have h0 : 0 ≤ θ := zero_le_one.trans hθ
  let c (X Y : ι → κ) (i : ι) : ℝ := if X i = T i ∧ Y i ≠ T i then
    θ * θ ^ #(same T Y) * three G d i X Y else 0
  have hc (X Y i) : 0 ≤ c X Y i := by
    unfold c
    split_ifs
    · exact mul_nonneg (by positivity) (three_nonneg h)
    · rfl
  calc
    _ ≤ ∑ X ∈ F, θ ^ #(same T X) * ∑ i ∈ same T X,
        ∑ Y ∈ F with Kept (same T X) X i Y ∧ Y i ≠ X i, three G d i X Y := by
      refine sum_le_sum fun X hX ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := forward_new (D := same T X) h hX
      linarith
    _ ≤ ∑ X ∈ F, ∑ i, ∑ Y ∈ F, c X Y i := by
      refine sum_le_sum fun X _ ↦ ?_
      rw [mul_sum]
      refine le_trans (sum_le_sum fun i hi ↦ ?_) (sum_le_sum_of_subset_of_nonneg
        (subset_univ (same T X)) fun i _ _ ↦ sum_nonneg fun Y _ ↦ hc X Y i)
      rw [mul_sum]
      refine le_trans (sum_le_sum fun Y hY ↦ ?_) (sum_le_sum_of_subset_of_nonneg
        (filter_subset (fun Y ↦ Kept (same T X) X i Y ∧ Y i ≠ X i) F) fun Y _ _ ↦ hc X Y i)
      obtain ⟨-, hk, hne⟩ := mem_filter.1 hY
      have hi' : T i = X i := (mem_filter.1 hi).2
      have h1 : #(same T X) ≤ #(same T Y) + 1 := by
        refine (card_le_card (t := insert i (same T Y)) fun k hk' ↦ ?_).trans (card_insert_le _ _)
        rw [mem_insert]
        by_cases e : k = i
        · exact Or.inl e
        · refine Or.inr (mem_filter.2 ⟨mem_univ k, ?_⟩)
          rw [hk k hk' e, (mem_filter.1 hk').2]
      simp only [c]
      rw [ite_eq_left ⟨hi'.symm, hi' ▸ hne⟩]
      refine mul_le_mul_of_nonneg_right ?_ (three_nonneg h)
      calc
        _ ≤ θ ^ (#(same T Y) + 1) := pow_le_pow_right₀ hθ h1
        _ = _ := by rw [pow_succ, mul_comm]
    _ ≤ ∑ X : ι → κ, ∑ i, ∑ Y ∈ F, c X Y i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ F) fun X _ _ ↦
        sum_nonneg fun i _ ↦ sum_nonneg fun Y _ ↦ hc X Y i
    _ = ∑ Y ∈ F, ∑ i, ∑ X : ι → κ, c X Y i := by
      rw [sum_comm, sum_comm (s := F)]
      exact sum_congr rfl fun i _ ↦ sum_comm
    _ ≤ ∑ Y ∈ F, ∑ i, if Y i ≠ T i then θ * θ ^ #(same T Y) * (37 / 3) else 0 := by
      refine sum_le_sum fun Y _ ↦ sum_le_sum fun i _ ↦ ?_
      by_cases hi : Y i ≠ T i
      · have e : ∑ X : ι → κ, c X Y i =
            θ * θ ^ #(same T Y) * ∑ X : ι → κ, if X i = T i then three G d i X Y else 0 := by
          rw [mul_sum]
          exact sum_congr rfl fun X _ ↦ by simp [c, hi]
        rw [e, ite_eq_left hi]
        exact mul_le_mul_of_nonneg_left (three_back h i (T i) Y) (by positivity)
      · rw [ite_eq_right hi]
        exact le_of_eq (sum_eq_zero fun X _ ↦ by simp [c, hi])
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun Y _ ↦ ?_
      have e : (#{i | Y i ≠ T i} : ℝ) = Fintype.card ι - #(same T Y) := by
        have h1 := card_filter_add_card_filter_not (s := (univ : Finset ι)) fun i ↦ T i = Y i
        rw [card_univ] at h1
        have h2 : #{i | Y i ≠ T i} = #{i | ¬ T i = Y i} := by simp only [ne_eq, eq_comm]
        rw [h2, ← h1, same]
        push_cast
        ring
      rw [← sum_filter, sum_const, nsmul_eq_mul, e]
      ring

/-- The derivative of the weight. -/
noncomputable def weight' (F : Finset (ι → κ)) (T : ι → κ) (θ : ℝ) : ℝ :=
  ∑ X ∈ F, #(same T X) * θ ^ (#(same T X) - 1)

omit [DecidableEq ι] [Fintype κ] in
theorem hasDerivAt_weight (T : ι → κ) (θ : ℝ) :
    HasDerivAt (weight F T) (weight' F T θ) θ := by
  unfold weight weight'
  exact HasDerivAt.fun_sum fun X _ ↦ hasDerivAt_pow _ θ

omit [DecidableEq ι] [Fintype κ] in
theorem mul_weight' (T : ι → κ) (θ : ℝ) :
    θ * weight' F T θ = ∑ X ∈ F, θ ^ #(same T X) * #(same T X) := by
  rw [weight', mul_sum]
  refine sum_congr rfl fun X _ ↦ ?_
  rcases Nat.eq_zero_or_pos #(same T X) with h | h
  · simp [h]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [hk, Nat.succ_sub_one, pow_succ]
    ring

omit [DecidableEq ι] [Fintype κ] in
theorem weight_pos (hF : F.Nonempty) (T : ι → κ) {θ : ℝ} (hθ : 0 < θ) : 0 < weight F T θ :=
  sum_pos (fun _ _ ↦ by positivity) hF

/-- The bound for the derivative. -/
theorem weight'_le (h : Closed G d F) (T : ι → κ) {θ : ℝ} (hθ : 1 ≤ θ) :
    (15 * d - 12 + 37 * θ) * (θ * weight' F T θ) ≤
      Fintype.card ι * (3 * d + 37 * θ) * weight F T θ := by
  have h1 := degree_rule h T hθ
  have e1 : ∑ X ∈ F, θ ^ #(same T X) * ((5 * d - 4) * #(same T X) - Fintype.card ι * d) =
      (5 * d - 4) * (θ * weight' F T θ) - Fintype.card ι * d * weight F T θ := by
    rw [mul_weight', weight, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun X _ ↦ by ring
  have e2 : ∑ Y ∈ F, θ ^ #(same T Y) * (Fintype.card ι - #(same T Y) : ℝ) =
      Fintype.card ι * weight F T θ - θ * weight' F T θ := by
    rw [mul_weight', weight, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun X _ ↦ by ring
  rw [e1, e2] at h1
  linarith

/-- **The growth of the weight from `1` to `θ`**, for the degree `e + 1`. -/
theorem weight_le {e : ℕ} (h : Closed G (e + 1) F) (hF : F.Nonempty) (T : ι → κ) {θ : ℝ}
    (hθ : 1 ≤ θ) :
    weight F T θ ^ (5 * e + 1) * ((15 * e + 40 : ℝ) ^ (4 * e)) ^ Fintype.card ι ≤
      (#F : ℝ) ^ (5 * e + 1) *
        (θ ^ (e + 1) * (15 * e + 3 + 37 * θ) ^ (4 * e)) ^ Fintype.card ι := by
  set n := Fintype.card ι
  let f : ℝ → ℝ := fun θ ↦ (5 * e + 1) * Real.log (weight F T θ) -
    n * ((e + 1) * Real.log θ + 4 * e * Real.log (15 * e + 3 + 37 * θ))
  have hf (x : ℝ) (hx : 1 ≤ x) : HasDerivAt f ((5 * e + 1) * (weight' F T x / weight F T x) -
      n * ((e + 1) * x⁻¹ + 4 * e * (37 / (15 * e + 3 + 37 * x)))) x := by
    have hx0 : 0 < x := by linarith
    have h1 := (hasDerivAt_weight (F := F) T x).log (weight_pos hF T hx0).ne'
    have h2 := Real.hasDerivAt_log hx0.ne'
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.log (15 * e + 3 + 37 * x))
        (37 / (15 * e + 3 + 37 * x)) x := by
      have := ((hasDerivAt_id' x).const_mul (37 : ℝ)).const_add (15 * e + 3 : ℝ)
      rw [mul_one] at this
      exact this.log (by positivity)
    exact (h1.const_mul _).fun_sub (((h2.const_mul _).fun_add (h3.const_mul _)).const_mul _)
  have anti : AntitoneOn f (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [interior_Ici] at hx
      exact (hf x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      have hx1 : 1 ≤ x := le_of_lt hx
      have hx0 : 0 < x := by linarith
      rw [(hf x hx1).deriv]
      have hW := weight_pos hF T hx0
      have h1 := weight'_le h T hx1
      push_cast at h1
      have hK : (0 : ℝ) < 15 * e + 3 + 37 * x := by positivity
      have h2 : weight' F T x / weight F T x ≤
          n * (3 * (e + 1) + 37 * x) / (x * (15 * e + 3 + 37 * x)) := by
        rw [div_le_div_iff₀ hW (by positivity)]
        linarith
      have h3 : (5 * e + 1) * (n * (3 * (e + 1) + 37 * x) / (x * (15 * e + 3 + 37 * x))) =
          n * ((e + 1) * x⁻¹ + 4 * e * (37 / (15 * e + 3 + 37 * x))) := by
        field_simp
        ring
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 5 * e + 1)
      linarith
  have hF' : (0 : ℝ) < #F := by exact_mod_cast hF.card_pos
  have hθ0 : 0 < θ := by linarith
  have hW := weight_pos hF T hθ0
  have h1 : f θ ≤ f 1 := anti (Set.mem_Ici.2 le_rfl) hθ hθ
  have e1 : weight F T 1 = #F := by simp [weight]
  have e2 : (15 * e + 3 + 37 * 1 : ℝ) = 15 * e + 40 := by ring
  simp only [f, e1, e2, Real.log_one, mul_zero, zero_add] at h1
  have hK : (0 : ℝ) < 15 * e + 3 + 37 * θ := by positivity
  have hK' : (0 : ℝ) < 15 * e + 40 := by positivity
  refine (Real.log_le_log_iff (by positivity) (by positivity)).1 ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith

/-- The potential of a member from `s = d a` on. -/
theorem le_weight (h : Closed G d F) (hn : 1 ≤ Fintype.card ι) {X : ι → κ} (hX : X ∈ F) {a : ℝ}
    (ha : 0 < a) (ha' : 7 * a ≤ 2) :
    (89 / 100 * d ^ 7 * (a ^ 2 * (2 + a) ^ 2 * (1 + a) ^ 3)) ^ Fintype.card ι ≤
      weight F X (1 + d * a) ^ 7 := by
  have hd := h.d_pos
  have hQ := Potential.ind_nonneg (F := F)
  set n := Fintype.card ι
  rw [← pot_eq_weight]
  set V := pot (ind F) (d * a) univ X
  have hV : 0 ≤ V := Potential.pot_nonneg hQ (by positivity)
  obtain ⟨Y, hY, h1⟩ := Potential.least_low h hn hQ (by positivity : (0 : ℝ) < d * a)
    (by gcongr; linarith : (d * a : ℝ) ≤ d * (2 / 7)) hX (by linarith)
  have h2 := Potential.from_two_sevenths h hn hY
  set W := pot (ind F) (d * (2 / 7)) univ Y
  have hW : 0 ≤ W := Potential.pot_nonneg hQ (by positivity)
  set P := a ^ 2 * (2 + a) ^ 2 * (1 + a) ^ 3
  have hP : 0 < P := by positivity
  have e1 : (d * a) ^ 2 * (2 * d + d * a) ^ 2 * (d + d * a) ^ 3 = (d : ℝ) ^ 7 * P := by ring
  have e2 : (d * (2 / 7)) ^ 2 * (2 * d + d * (2 / 7)) ^ 2 * (d + d * (2 / 7)) ^ 3 =
    (d : ℝ) ^ 7 * ((2 / 7) ^ 2 * (16 / 7) ^ 2 * (9 / 7) ^ 3) := by ring
  rw [e1, e2] at h1
  set R : ℝ := (2 / 7) ^ 2 * (16 / 7) ^ 2 * (9 / 7) ^ 3
  have h3 := pow_le_pow_left₀ (by positivity) h2 7
  have hc : (89 / 100 * R * (188541 / 100000) ^ 7 : ℝ) ≤ (182857 / 100000) ^ 7 := by
    simp only [R]; norm_num
  refine le_of_mul_le_mul_left ?_
    (by positivity : (0 : ℝ) < ((188541 / 100000) ^ 7 * (d ^ 7 * R)) ^ n)
  calc
    _ = ((89 / 100 * R * (188541 / 100000) ^ 7) * d ^ 7) ^ n * (d ^ 7 * P) ^ n := by
      rw [← mul_pow, ← mul_pow]; congr 1; ring
    _ ≤ ((182857 / 100000) ^ 7 * d ^ 7) ^ n * (d ^ 7 * P) ^ n := by gcongr
    _ = ((182857 / 100000 * d) ^ n) ^ 7 * (d ^ 7 * P) ^ n := by
      rw [← mul_pow (182857 / 100000 : ℝ), pow_right_comm]
    _ ≤ ((188541 / 100000) ^ n * W) ^ 7 * (d ^ 7 * P) ^ n := by gcongr
    _ = ((188541 / 100000) ^ 7) ^ n * (W ^ 7 * (d ^ 7 * P) ^ n) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 7]; ring
    _ ≤ ((188541 / 100000) ^ 7) ^ n * (V ^ 7 * (d ^ 7 * R) ^ n) := by gcongr
    _ = _ := by rw [mul_pow ((188541 / 100000 : ℝ) ^ 7)]; ring

/-- **The count for a single degree.** Any `B` that satisfies the numerical inequality for some
`a` in `(0, 2 / 7]` is a base. -/
theorem count_degree {e : ℕ} (h : Closed G (e + 1) F) (hF : F.Nonempty) {a B : ℝ}
    (ha : 0 < a) (ha' : 7 * a ≤ 2) (hB : 0 ≤ B)
    (H : B ^ (7 * (5 * e + 1)) * ((1 + (e + 1) * a) ^ (e + 1) *
        (15 * e + 40 + 37 * ((e + 1) * a)) ^ (4 * e)) ^ 7 ≤
      (89 / 100 * (e + 1) ^ 7 * (a ^ 2 * (2 + a) ^ 2 * (1 + a) ^ 3)) ^ (5 * e + 1) *
        ((15 * e + 40) ^ (4 * e)) ^ 7) : B ^ Fintype.card ι ≤ #F := by
  have hF' : (0 : ℝ) < #F := by exact_mod_cast hF.card_pos
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · rw [hn, pow_zero]
    exact_mod_cast hF.card_pos
  obtain ⟨X, hX⟩ := hF
  have h1 := le_weight h hn hX ha ha'
  have h2 := weight_le h ⟨X, hX⟩ X (θ := 1 + (e + 1) * a) (le_add_of_nonneg_right (by positivity))
  push_cast at h1
  set n := Fintype.card ι
  set W := weight F X (1 + (e + 1) * a)
  have hW : 0 < W := weight_pos ⟨X, hX⟩ X (by positivity)
  have e1 : (15 * e + 3 + 37 * (1 + (e + 1) * a) : ℝ) = 15 * e + 40 + 37 * ((e + 1) * a) := by ring
  rw [e1] at h2
  set K := 5 * e + 1
  set S : ℝ := (15 * e + 40) ^ (4 * e)
  set P : ℝ := (1 + (e + 1) * a) ^ (e + 1) * (15 * e + 40 + 37 * ((e + 1) * a)) ^ (4 * e)
  set R : ℝ := 89 / 100 * (e + 1) ^ 7 * (a ^ 2 * (2 + a) ^ 2 * (1 + a) ^ 3)
  have hS : 0 < S := by positivity
  have hP : 0 < P := by positivity
  have hR : 0 < R := by positivity
  refine (pow_le_pow_iff_left₀ (by positivity) hF'.le (by omega : 7 * K ≠ 0)).1 ?_
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (P ^ 7) ^ n)
  calc
    _ = (B ^ (7 * K) * P ^ 7) ^ n := by rw [mul_pow (B ^ (7 * K)), pow_right_comm B n]
    _ ≤ (R ^ K * S ^ 7) ^ n := by gcongr
    _ = (R ^ n) ^ K * (S ^ n) ^ 7 := by
      rw [mul_pow, pow_right_comm R, pow_right_comm S]
    _ ≤ (W ^ 7) ^ K * (S ^ n) ^ 7 := by gcongr
    _ = (W ^ K * S ^ n) ^ 7 := by rw [mul_pow, pow_right_comm W]
    _ ≤ (#F ^ K * P ^ n) ^ 7 := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm K 7, pow_right_comm P]

end MoreTransversals

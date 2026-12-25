module

public import ConstantTen.Copies
public import ConstantNine.Iterate

@[expose] public section

/-!
# The count

With `240 * m` rows, the agreements with a member of the family are counted on `61 * m` rows. The
three rules of `ConstantTen.Upper` are used for more than `160 * m`, more than `117 * m` and the
remaining numbers of rows. Many copies of the graph remove the polynomial error.
-/

namespace ConstantNine

open Finset Function Nat Filter
open ConstantTen (Closed agree agree_of_rule phase ext mem_ext power card_power le_factorial
  factorial_le mul_le_factorial factorial_le_mul)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)} {X₀ : ι → κ}

/-- With `240 * m` rows, the number of agreements on `61 * m` rows. -/
theorem agree_ge (h : Closed G d F) (hX : X₀ ∈ F) {m : ℕ} (hm : Fintype.card ι = 240 * m) :
    (d : ℝ) ^ (179 * m) * (64 / 99) ^ (56 * m) * 2 ^ (80 * m) *
        ((120 * m)! * (80 * m)! * (57 * m)!) ≤
      (179 * m)! * (40 * m)! * (37 * m)! * m ! * agree F X₀ (61 * m) := by
  have hN : (Fintype.card ι : ℝ) = 240 * m := by exact_mod_cast hm
  have hd := h.d_pos
  have h0 : 1 ≤ agree F X₀ (240 * m) := by
    have h1 : X₀ ∈ ext F X₀ univ := mem_ext.2 ⟨hX, fun _ _ ↦ rfl⟩
    have h2 : (1 : ℝ) ≤ #(ext F X₀ univ) := by exact_mod_cast card_pos.2 ⟨_, h1⟩
    refine h2.trans (single_le_sum (f := fun D ↦ (#(ext F X₀ D) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) ?_)
    simp [mem_powersetCard, hm]
  have p1 := phase (fun t ↦ agree F X₀ (240 * m - t)) (c := 2 * d) (by positivity) 0
    (120 * m) (80 * m) (by omega) fun t ht ↦ by
      have e : 240 * m - t = 240 * m - (t + 1) + 1 := by omega
      have := agree_of_rule (F := F) (X₀ := X₀) (r := 240 * m - (t + 1)) (d := d)
        (a := 2 * (240 * m - t) - 240 * m) (c := 1) fun D hD ↦ by
          have h1 := h.direct_rule (D := D) (X₀ := X₀)
          rw [hD, ← e, hN, Nat.cast_sub (by omega)] at h1
          push_cast at h1
          linarith
      rw [← e, hN, Nat.cast_sub (by omega)] at this
      rw [Nat.cast_sub (by omega)]
      push_cast at this ⊢
      linarith
  have p2 := phase (fun t ↦ agree F X₀ (160 * m - t)) (c := d) (by positivity) (80 * m)
    (80 * m) (43 * m) (by omega) fun t ht ↦ by
      have e : 160 * m - t = 160 * m - (t + 1) + 1 := by omega
      have := agree_of_rule (F := F) (X₀ := X₀) (r := 160 * m - (t + 1)) (d := d)
        (a := 3 * (160 * m - t) - 240 * m) (c := 3) fun D hD ↦ by
          have h1 := h.single_rule (D := D) (X₀ := X₀)
          rw [hD, ← e, hN, Nat.cast_sub (by omega)] at h1
          push_cast at h1
          linarith
      rw [← e, hN, Nat.cast_sub (by omega)] at this
      rw [Nat.cast_sub (by omega)]
      push_cast at this ⊢
      linarith
  have p3 := phase (fun t ↦ agree F X₀ (117 * m - t)) (c := 64 / 99 * d) (by positivity) (123 * m)
    (57 * m) (56 * m) (by omega) fun t ht ↦ by
      have e : 117 * m - t = 117 * m - (t + 1) + 1 := by omega
      have := agree_of_rule (F := F) (X₀ := X₀) (r := 117 * m - (t + 1)) (d := d)
        (a := 4 * (117 * m - t) - 240 * m) (c := 99 / 16) fun D hD ↦ by
          have h1 := h.allSteps_rule (D := D) (X₀ := X₀)
          rw [hD, ← e, hN, Nat.cast_sub (by omega)] at h1
          push_cast at h1
          linarith
      rw [← e, hN, Nat.cast_sub (by omega)] at this
      rw [Nat.cast_sub (by omega)]
      push_cast at this ⊢
      linarith
  have e1 : 240 * m - 80 * m = 160 * m := by omega
  have e2 : 160 * m - 43 * m = 117 * m := by omega
  have e3 : 117 * m - 56 * m = 61 * m := by omega
  have e4 : 120 * m - 80 * m = 40 * m := by omega
  have e5 : 80 * m - 43 * m = 37 * m := by omega
  have e6 : 80 * m + 43 * m = 123 * m := by omega
  have e7 : 57 * m - 56 * m = m := by omega
  have e8 : 123 * m + 56 * m = 179 * m := by omega
  simp only [Nat.sub_zero, zero_add, e1, e2, e3, e4, e5, e6, e7, e8,
    Nat.factorial_zero, Nat.cast_one, one_mul, mul_pow] at p1 p2 p3
  set A61 := agree F X₀ (61 * m)
  set A117 := agree F X₀ (117 * m)
  set A160 := agree F X₀ (160 * m)
  have q1 : (2 : ℝ) ^ (80 * m) * d ^ (80 * m) * (120 * m)! ≤ (80 * m)! * (40 * m)! * A160 :=
    (le_mul_of_one_le_right (by positivity) h0).trans p1
  have f80 : (0 : ℝ) < (80 * m)! := by positivity
  have f123 : (0 : ℝ) < (123 * m)! := by positivity
  -- multiply the three inequalities and cancel
  have q2 := mul_le_mul_of_nonneg_left q1
    (by positivity : (0 : ℝ) ≤ d ^ (43 * m) * (80 * m)!)
  have q3 := mul_le_mul_of_nonneg_left p2 (by positivity : (0 : ℝ) ≤ (40 * m)!)
  have q4 : (d : ℝ) ^ (43 * m) * (80 * m)! * (2 ^ (80 * m) * d ^ (80 * m) * (120 * m)!) ≤
      (40 * m)! * ((123 * m)! * (37 * m)! * A117) := by linarith
  have q5 := mul_le_mul_of_nonneg_left q4
    (by positivity : (0 : ℝ) ≤ (64 / 99) ^ (56 * m) * d ^ (56 * m) * (57 * m)!)
  have q6 := mul_le_mul_of_nonneg_left p3 (by positivity : (0 : ℝ) ≤ (40 * m)! * (37 * m)!)
  have e9 : (d : ℝ) ^ (179 * m) = d ^ (56 * m) * d ^ (43 * m) * d ^ (80 * m) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e9]
  linarith

/-- The two bases whose quotient decides about the constant `9`. -/
noncomputable def lower : ℝ :=
  9 ^ 240 * (64 / 99) ^ 56 * 2 ^ 80 * 120 ^ 120 * 80 ^ 80 * 57 ^ 57 * 61 ^ 61

noncomputable def upper : ℝ := 11 ^ 30 * 128.41 ^ 61 * 240 ^ 240 * 40 ^ 40 * 37 ^ 37

theorem upper_lt_lower : upper < lower := by norm_num [upper, lower]

/-- The bound with a polynomial error. -/
theorem approx (h : Closed G d F) {m : ℕ} (hm : Fintype.card ι = 240 * m) (hm' : 21 ≤ m)
    (hF : F.Nonempty) : ((d : ℝ) / 9) ^ (240 * m) * (lower / upper) ^ m ≤
      710400 * Real.exp 1 ^ 4 * m ^ 4 * #F := by
  have hd := h.d_pos
  have he := Real.exp_pos 1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let a : ℝ := (d : ℝ) ^ (179 * m) * (64 / 99) ^ (56 * m) * 2 ^ (80 * m) *
    ((120 * m)! * (80 * m)! * (57 * m)!) / ((179 * m)! * (40 * m)! * (37 * m)! * m !)
  have h1 := half_le h (r := 61 * m) (a := a) (by omega) (by positivity) (fun X hX ↦ by
    rw [div_le_iff₀ (by positivity)]
    linarith [agree_ge h hX hm]) hF
  have h2 : ((240 * m).choose (61 * m) : ℝ) * ((61 * m)! * (179 * m)!) = (240 * m)! := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : 61 * m ≤ 240 * m)
    rw [show 240 * m - 61 * m = 179 * m by omega, mul_assoc] at this
    exact_mod_cast this
  have h3 : (11 : ℝ) ^ ((Fintype.card ι : ℝ) / 8) = (11 ^ 30) ^ m := by
    rw [← pow_mul, ← Real.rpow_natCast]
    congr 1
    rw [hm]
    push_cast
    ring
  rw [h3, hm] at h1
  -- clear the denominators
  have h4 : (d : ℝ) ^ (240 * m) * (64 / 99) ^ (56 * m) * 2 ^ (80 * m) *
      ((120 * m)! * (80 * m)! * (57 * m)! * (61 * m)!) ≤
        2 * (11 ^ 30) ^ m * #F * 128.41 ^ (61 * m) *
          ((240 * m)! * (40 * m)! * (37 * m)! * m !) := by
    have h5 := mul_le_mul_of_nonneg_right h1 (by positivity :
      (0 : ℝ) ≤ 2 * d ^ (61 * m) * ((61 * m)! * (179 * m)! * (40 * m)! * (37 * m)! * m !))
    have e1 : (d : ℝ) ^ (240 * m) = d ^ (179 * m) * d ^ (61 * m) := by
      rw [← pow_add]; congr 1; omega
    refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
    · rw [e1]
      simp only [a]
      field_simp
    · rw [← h2, div_pow]
      field_simp
  let q := (m : ℝ) / Real.exp 1
  have hq : 0 < q := by positivity
  have f120 := mul_le_factorial 120 m
  have f80 := mul_le_factorial 80 m
  have f57 := mul_le_factorial 57 m
  have f61 := mul_le_factorial 61 m
  have g240 := factorial_le_mul (by omega : 1 ≤ 240 * m)
  have g40 := factorial_le_mul (by omega : 1 ≤ 40 * m)
  have g37 := factorial_le_mul (by omega : 1 ≤ 37 * m)
  have g1 := ConstantTen.factorial_le (by omega : 1 ≤ m)
  rw [Nat.cast_ofNat] at f120 f80 f57 f61 g240 g40 g37
  -- the powers of `120` and so on stay closed
  generalize e120 : (120 : ℝ) ^ 120 = c120 at f120
  generalize e80 : (80 : ℝ) ^ 80 = c80 at f80
  generalize e57 : (57 : ℝ) ^ 57 = c57 at f57
  generalize e61 : (61 : ℝ) ^ 61 = c61 at f61
  generalize e240 : (240 : ℝ) ^ 240 = c240 at g240
  generalize e40 : (40 : ℝ) ^ 40 = c40 at g40
  generalize e37 : (37 : ℝ) ^ 37 = c37 at g37
  have p120 : 0 < c120 := e120 ▸ by positivity
  have p80 : 0 < c80 := e80 ▸ by positivity
  have p57 : 0 < c57 := e57 ▸ by positivity
  have p61 : 0 < c61 := e61 ▸ by positivity
  have p240 : 0 < c240 := e240 ▸ by positivity
  have p40 : 0 < c40 := e40 ▸ by positivity
  have p37 : 0 < c37 := e37 ▸ by positivity
  have h5 : (d : ℝ) ^ (240 * m) * (64 / 99) ^ (56 * m) * 2 ^ (80 * m) *
      ((c120 ^ m * q ^ (120 * m)) * (c80 ^ m * q ^ (80 * m)) * (c57 ^ m * q ^ (57 * m)) *
        (c61 ^ m * q ^ (61 * m))) ≤
      2 * (11 ^ 30) ^ m * #F * 128.41 ^ (61 * m) *
        ((Real.exp 1 * 240 * m * (c240 ^ m * q ^ (240 * m))) *
          (Real.exp 1 * 40 * m * (c40 ^ m * q ^ (40 * m))) *
          (Real.exp 1 * 37 * m * (c37 ^ m * q ^ (37 * m))) * (Real.exp 1 * m * q ^ m)) := by
    refine le_trans ?_ (h4.trans ?_) <;> gcongr
  have e2 : (d : ℝ) ^ (240 * m) = (d / 9) ^ (240 * m) * (9 ^ 240) ^ m := by
    rw [← pow_mul, ← mul_pow]; congr 1; field_simp
  have hu : 0 < upper := by unfold upper; positivity
  rw [div_pow lower, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < q ^ (318 * m))
  have q1 : q ^ (318 * m) = q ^ (120 * m) * q ^ (80 * m) * q ^ (57 * m) * q ^ (61 * m) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have q2 : q ^ (318 * m) = q ^ (240 * m) * q ^ (40 * m) * q ^ (37 * m) * q ^ m := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have l1 : lower ^ m = (9 ^ 240) ^ m * (64 / 99) ^ (56 * m) * 2 ^ (80 * m) *
      (c120 ^ m * c80 ^ m * c57 ^ m * c61 ^ m) := by
    rw [lower, e120, e80, e57, e61, pow_mul (64 / 99 : ℝ), pow_mul (2 : ℝ)]
    simp only [mul_pow _ _ m]
    ac_rfl
  have u1 : upper ^ m = (11 ^ 30) ^ m * 128.41 ^ (61 * m) * (c240 ^ m * c40 ^ m * c37 ^ m) := by
    rw [upper, e240, e40, e37, pow_mul (128.41 : ℝ)]
    simp only [mul_pow _ _ m]
    ac_rfl
  refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
  · rw [e2, l1, q1]
    generalize ((9 : ℝ) ^ 240) ^ m = x1
    generalize (64 / 99 : ℝ) ^ (56 * m) = x2
    generalize (2 : ℝ) ^ (80 * m) = x3
    generalize ((d : ℝ) / 9) ^ (240 * m) = x4
    ring
  · rw [u1, q2]
    generalize ((11 : ℝ) ^ 30) ^ m = x1
    generalize (128.41 : ℝ) ^ (61 * m) = x2
    generalize q ^ (240 * m) = x3
    generalize q ^ (40 * m) = x4
    generalize q ^ (37 * m) = x5
    ring

/-- **The count for closed families of full transversals.** -/
theorem count {n : ℕ} (hn : 1 ≤ n) (hι : Fintype.card ι = n) (h : Closed G d F)
    (hF : F.Nonempty) : ((d : ℝ) / 9) ^ n ≤ #F := by
  by_contra! hlt
  have hd := h.d_pos
  have hu : 0 < upper := by unfold upper; positivity
  set θ := lower / upper
  have hθ : 1 < θ := (one_lt_div hu).2 upper_lt_lower
  set K := 710400 * Real.exp 1 ^ 4
  have hK : 0 < K := by positivity
  have key (s : ℕ) (hs : 21 ≤ s) : θ ^ (s * n) ≤ K * ((s * n : ℕ) : ℝ) ^ 4 := by
    have hc : Fintype.card (Fin (240 * s) × ι) = 240 * (s * n) := by
      rw [Fintype.card_prod, Fintype.card_fin, hι, mul_assoc]
    have h1 := approx (h.power (240 * s)) hc (by nlinarith) (by
      rw [← card_pos, card_power]
      exact pow_pos (card_pos.2 hF) _)
    rw [card_power] at h1
    have h2 : ((d : ℝ) / 9) ^ (240 * (s * n)) = (((d : ℝ) / 9) ^ n) ^ (240 * s) := by
      rw [← pow_mul]; congr 1; ring
    have h3 : (#F : ℝ) ^ (240 * s) ≤ (((d : ℝ) / 9) ^ n) ^ (240 * s) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le _
    have h4 : (0 : ℝ) < (((d : ℝ) / 9) ^ n) ^ (240 * s) := by positivity
    rw [h2] at h1
    refine le_of_mul_le_mul_left ?_ h4
    refine h1.trans ?_
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (by positivity)
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 4 hθ
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (lim.eventually_lt_const (by positivity : 0 < 1 / K))
  have h1 := hs₀ ((s₀ + 21) * n) (by nlinarith)
  have h2 := key (s₀ + 21) (by omega)
  rw [div_lt_div_iff₀ (by positivity) hK] at h1
  linarith

end ConstantNine

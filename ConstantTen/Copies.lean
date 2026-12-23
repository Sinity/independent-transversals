module

public import ConstantTen.Iterate

@[expose] public section

/-!
# Many copies

`t` disjoint copies of a graph have the `t`-th power of the number of transversals. So a bound
with an error factor that is polynomial in the number of rows gives a bound without error.
-/

namespace ConstantTen

open Finset Function Nat Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}

/-- `t` disjoint copies of `G`. -/
def copies (G : SimpleGraph (ι × κ)) (t : ℕ) : SimpleGraph ((Fin t × ι) × κ) where
  Adj u v := u.1.1 = v.1.1 ∧ G.Adj (u.1.2, u.2) (v.1.2, v.2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.2⟩

instance (t : ℕ) : DecidableRel (copies G t).Adj := fun _ _ ↦ by
  unfold copies; infer_instance

def power (F : Finset (ι → κ)) (t : ℕ) : Finset (Fin t × ι → κ) :=
  (Fintype.piFinset fun _ : Fin t ↦ F).map (Equiv.curry (Fin t) ι κ).symm.toEmbedding

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem card_power (t : ℕ) : #(power F t) = #F ^ t := by
  rw [power, card_map, Fintype.card_piFinset_const]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem mem_power {t : ℕ} {X : Fin t × ι → κ} : X ∈ power F t ↔ ∀ s, (fun i ↦ X (s, i)) ∈ F := by
  rw [power, mem_map_equiv, Fintype.mem_piFinset]
  rfl

omit [DecidableEq κ] in
theorem Closed.power (h : Closed G d F) (t : ℕ) : Closed (copies G t) d (power F t) where
  pos := h.pos
  size := h.size
  rows u v e he := h.rows _ _ e.2 (by rw [he])
  degree v := by
    refine le_trans ?_ (h.degree (v.1.2, v.2))
    refine card_le_card_of_injOn (fun w ↦ (w.1.2, w.2)) (fun w hw ↦ ?_) fun w hw w' hw' e ↦ ?_
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      exact hw.2
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw hw'
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext (Prod.ext (hw.1.symm.trans hw'.1) e1) e2
  indep X hX i j e := by
    obtain ⟨s, i⟩ := i
    obtain ⟨s', j⟩ := j
    obtain ⟨rfl, e⟩ := e
    exact h.indep _ (mem_power.1 hX s) i j e
  move X hX v hv := by
    refine mem_power.2 fun s ↦ ?_
    obtain ⟨⟨s', i⟩, a⟩ := v
    by_cases hs : s = s'
    · subst hs
      have h1 := h.move _ (mem_power.1 hX s) (i, a) (bl_eq_empty.2 fun j e ↦
        bl_eq_empty.1 hv (s, j) ⟨rfl, e⟩)
      convert h1 using 1
      funext j
      by_cases hj : j = i <;> simp [hj]
    · convert mem_power.1 hX s using 1
      funext j
      simp [hs]

theorem le_factorial (k : ℕ) : ((k : ℝ) / Real.exp 1) ^ k ≤ k ! := by
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  rw [div_le_iff₀ (by positivity)] at h
  rw [div_pow, ← Real.exp_natCast_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem factorial_le {k : ℕ} (hk : 1 ≤ k) :
    (k ! : ℝ) ≤ Real.exp 1 * k * (k / Real.exp 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have := Real.exp_pos 1
    simp only [factorial_one, Nat.cast_one, pow_one]
    field_simp
    rfl
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have he := Real.exp_pos 1
    -- `e * k ^ (k + 1) ≤ (k + 1) ^ (k + 1)`
    have key : Real.exp 1 * (k : ℝ) ^ (k + 1) ≤ ((k : ℝ) + 1) ^ (k + 1) := by
      have h1 : (k : ℝ) / (k + 1) ≤ Real.exp (-(1 / (k + 1))) := by
        have := Real.add_one_le_exp (-(1 / ((k : ℝ) + 1)))
        have e : (k : ℝ) / (k + 1) = -(1 / (k + 1)) + 1 := by field_simp; ring
        rwa [e]
      have h2 := pow_le_pow_left₀ (by positivity) h1 (k + 1)
      rw [← Real.exp_natCast_mul] at h2
      have e : ((k + 1 : ℕ) : ℝ) * -(1 / ((k : ℝ) + 1)) = -1 := by push_cast; field_simp
      rw [e, Real.exp_neg, div_pow, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
        le_div_iff₀ he] at h2
      linarith
    rw [factorial_succ]
    push_cast
    calc
      ((k : ℝ) + 1) * k ! ≤ (k + 1) * (Real.exp 1 * k * (k / Real.exp 1) ^ k) := by gcongr
      _ = (k + 1) * (Real.exp 1 * k ^ (k + 1)) / Real.exp 1 ^ k := by
        rw [div_pow, pow_succ]; field_simp
      _ ≤ (k + 1) * (k + 1) ^ (k + 1) / Real.exp 1 ^ k := by gcongr
      _ = _ := by rw [div_pow, pow_succ (Real.exp 1)]; field_simp

theorem mul_le_factorial (a m : ℕ) :
    ((a : ℝ) ^ a) ^ m * ((m : ℝ) / Real.exp 1) ^ (a * m) ≤ (a * m)! := by
  refine le_trans (le_of_eq ?_) (le_factorial (a * m))
  rw [← pow_mul, ← mul_pow]
  push_cast
  ring

theorem factorial_le_mul {a m : ℕ} (h : 1 ≤ a * m) : ((a * m)! : ℝ) ≤
    Real.exp 1 * a * m * (((a : ℝ) ^ a) ^ m * ((m : ℝ) / Real.exp 1) ^ (a * m)) := by
  refine (factorial_le h).trans (le_of_eq ?_)
  rw [← pow_mul, ← mul_pow]
  push_cast
  ring

/-- The two bases whose quotient decides about the constant `10`. -/
noncomputable def lower : ℝ :=
  10 ^ 24 * (64 / 99) ^ 6 * 2 ^ 8 * (6 ^ 6) ^ 2 * 8 ^ 8 * 12 ^ 12

noncomputable def upper : ℝ := 11 ^ 3 * 193.3 ^ 6 * 24 ^ 24 * (4 ^ 4) ^ 2

theorem upper_lt_lower : upper < lower := by norm_num [upper, lower]

/-- The bound with a polynomial error. -/
theorem Closed.approx (h : Closed G d F) {m : ℕ} (hm : Fintype.card ι = 24 * m) (hm' : 21 ≤ m)
    (hF : F.Nonempty) : ((d : ℝ) / 10) ^ (24 * m) * (lower / upper) ^ m ≤
      768 * Real.exp 1 ^ 3 * m ^ 3 * #F := by
  have hd := h.d_pos
  have he := Real.exp_pos 1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let a : ℝ := (d : ℝ) ^ (18 * m) * (64 / 99) ^ (6 * m) * 2 ^ (8 * m) *
    ((6 * m)! * (8 * m)! * (12 * m)!) / ((18 * m)! * (4 * m)! ^ 2)
  have h1 := h.half_le (r := 6 * m) (a := a) (by omega) (by positivity) (fun X hX ↦ by
    rw [div_le_iff₀ (by positivity)]
    linarith [h.agree_ge hX hm]) hF
  have h2 : ((24 * m).choose (6 * m) : ℝ) * ((6 * m)! * (18 * m)!) = (24 * m)! := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : 6 * m ≤ 24 * m)
    rw [show 24 * m - 6 * m = 18 * m by omega, mul_assoc] at this
    exact_mod_cast this
  have h3 : (11 : ℝ) ^ ((Fintype.card ι : ℝ) / 8) = (11 ^ 3) ^ m := by
    rw [← pow_mul, ← Real.rpow_natCast]
    congr 1
    rw [hm]
    push_cast
    ring
  rw [h3, hm] at h1
  -- clear the denominators
  have h4 : (d : ℝ) ^ (24 * m) * (64 / 99) ^ (6 * m) * 2 ^ (8 * m) *
      ((6 * m)! ^ 2 * (8 * m)! * (12 * m)!) ≤
        2 * (11 ^ 3) ^ m * #F * 193.3 ^ (6 * m) * ((24 * m)! * (4 * m)! ^ 2) := by
    have h5 := mul_le_mul_of_nonneg_right h1
      (by positivity : (0 : ℝ) ≤ 2 * d ^ (6 * m) * ((6 * m)! * (18 * m)! * (4 * m)! ^ 2))
    have e1 : (d : ℝ) ^ (24 * m) = d ^ (18 * m) * d ^ (6 * m) := by rw [← pow_add]; congr 1; omega
    refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
    · rw [e1]
      simp only [a]
      field_simp
    · rw [← h2, div_pow]
      field_simp
  let q := (m : ℝ) / Real.exp 1
  have hq : 0 < q := by positivity
  have f6 := mul_le_factorial 6 m
  have f8 := mul_le_factorial 8 m
  have f12 := mul_le_factorial 12 m
  have g24 := factorial_le_mul (by omega : 1 ≤ 24 * m)
  have g4 := factorial_le_mul (by omega : 1 ≤ 4 * m)
  push_cast at f6 f8 f12 g24 g4
  have h5 : (d : ℝ) ^ (24 * m) * (64 / 99) ^ (6 * m) * 2 ^ (8 * m) *
      ((((6 : ℝ) ^ 6) ^ m * q ^ (6 * m)) ^ 2 * ((8 ^ 8) ^ m * q ^ (8 * m)) *
        ((12 ^ 12) ^ m * q ^ (12 * m))) ≤
      2 * (11 ^ 3) ^ m * #F * 193.3 ^ (6 * m) *
        (Real.exp 1 * 24 * m * ((24 ^ 24) ^ m * q ^ (24 * m)) *
          (Real.exp 1 * 4 * m * ((4 ^ 4) ^ m * q ^ (4 * m))) ^ 2) := by
    refine le_trans ?_ (h4.trans ?_) <;> gcongr
  have e2 : (d : ℝ) ^ (24 * m) = (d / 10) ^ (24 * m) * (10 ^ 24) ^ m := by
    rw [← pow_mul, ← mul_pow]; congr 1; field_simp
  have hu : 0 < upper := by unfold upper; positivity
  rw [div_pow lower, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < q ^ (32 * m))
  refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
  · rw [e2, lower]
    simp only [mul_pow, ← pow_mul]
    ring
  · rw [upper]
    simp only [mul_pow, ← pow_mul]
    ring

/-- **The count for closed families of full transversals.** -/
theorem Closed.count {n : ℕ} (hn : 1 ≤ n) (hι : Fintype.card ι = n) (h : Closed G d F)
    (hF : F.Nonempty) : ((d : ℝ) / 10) ^ n ≤ #F := by
  by_contra! hlt
  have hd := h.d_pos
  have hu : 0 < upper := by unfold upper; positivity
  set θ := lower / upper
  have hθ : 1 < θ := (one_lt_div hu).2 upper_lt_lower
  set K := 768 * Real.exp 1 ^ 3
  have hK : 0 < K := by positivity
  have key (s : ℕ) (hs : 21 ≤ s) : θ ^ (s * n) ≤ K * ((s * n : ℕ) : ℝ) ^ 3 := by
    have hc : Fintype.card (Fin (24 * s) × ι) = 24 * (s * n) := by
      rw [Fintype.card_prod, Fintype.card_fin, hι, mul_assoc]
    have h1 := (h.power (24 * s)).approx hc (by nlinarith) (by
      rw [← card_pos, card_power]
      exact pow_pos (card_pos.2 hF) _)
    rw [card_power] at h1
    have h2 : ((d : ℝ) / 10) ^ (24 * (s * n)) = (((d : ℝ) / 10) ^ n) ^ (24 * s) := by
      rw [← pow_mul]; congr 1; ring
    have h3 : (#F : ℝ) ^ (24 * s) ≤ (((d : ℝ) / 10) ^ n) ^ (24 * s) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le _
    have h4 : (0 : ℝ) < (((d : ℝ) / 10) ^ n) ^ (24 * s) := by positivity
    rw [h2] at h1
    refine le_of_mul_le_mul_left ?_ h4
    refine h1.trans ?_
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (by positivity)
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 3 hθ
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (lim.eventually_lt_const (by positivity : 0 < 1 / K))
  have h1 := hs₀ ((s₀ + 21) * n) (by nlinarith)
  have h2 := key (s₀ + 21) (by omega)
  rw [div_lt_div_iff₀ (by positivity) hK] at h1
  linarith

end ConstantTen

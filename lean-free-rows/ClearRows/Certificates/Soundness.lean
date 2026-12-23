module

public import ClearRows.Certificates.Checker
public import ClearRows.Certificates.Draw
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Soundness of the checker

* `Poly.eval`: the value of a polynomial for a draw.
* `Term.mean_nonneg`: a term has a nonnegative mean if all loads are at most `1 / 2`.
* `Frame.meanSum_eq_zero`: polynomials that pass the check have total mean zero.
-/

@[expose] public section

open Finset

namespace ClearRows

variable {n : ℕ} {V : Type*} [Fintype V] (G : RowSystem n V)

/-! ### Values of polynomials -/

/-- The place number `p`. -/
def place [NeZero n] (p : ℕ) : Place n :=
  (Fin.ofNat 3 (p / (2 * n)), Fin.ofNat n (p / 2), Fin.ofNat 2 p)

/-- The number of a place. -/
def placeNum (a : Place n) : ℕ := 2 * n * a.1 + 2 * a.2.1 + a.2.2

lemma placeNum_lt (a : Place n) : placeNum a < 6 * n := by
  obtain ⟨s, r, i⟩ := a
  simp only [placeNum]
  fin_cases s <;> simp <;> omega

variable [NeZero n]

lemma place_placeNum (a : Place n) : place (placeNum a) = a := by
  obtain ⟨s, r, i⟩ := a
  have h : placeNum (s, r, i) = 2 * (n * s + r) + i := by simp only [placeNum]; ring
  have h2 : (2 * (n * s + r) + i) / 2 = n * (s : ℕ) + r := by omega
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
    simp only [place, Fin.val_ofNat, h]
  · rw [← Nat.div_div_eq_div_mul, h2, Nat.mul_add_div (NeZero.pos n), Nat.div_eq_of_lt r.2,
      add_zero, Nat.mod_eq_of_lt s.2]
  · rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  · omega

lemma placeNum_place {p : ℕ} (hp : p < 6 * n) : placeNum (place p : Place n) = p := by
  have h1 : p / (2 * n) < 3 := (Nat.div_lt_iff_lt_mul (by have := NeZero.pos n; omega)).mpr
    (by linarith)
  have h2 : p / (2 * n) = p / 2 / n := (Nat.div_div_eq_div_mul _ _ _).symm
  have h3 := Nat.div_add_mod (p / 2) n
  simp only [placeNum, place, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt h1, h2, mul_assoc]
  omega

/-- The place of a position in a row of a part. -/
lemma place_fst {p k : ℕ} (hp : p < 2 * n * k) (hk : k ≤ 3) : ((place p : Place n).1 : ℕ) < k := by
  have h : p / (2 * n) < k := Nat.div_lt_of_lt_mul hp
  simpa only [place, Fin.val_ofNat, Nat.mod_eq_of_lt (h.trans_le hk)] using h

/-- The product of `c` over the pairs. -/
noncomputable def pairProd (L : List Pair) (y : Place n → V) : ℝ :=
  (L.map fun e ↦ G.c (y (place e.1)) (y (place e.2))).prod

/-- The value of a polynomial for the draw `y`. -/
noncomputable def eval (p : Poly) (y : Place n → V) : ℝ :=
  (p.map fun t ↦ (t.1 : ℝ) * pairProd G t.2 y).sum

namespace Poly

variable (y : Place n → V)

lemma eval_append (p q : Poly) : eval G (p ++ q) y = eval G p y + eval G q y := by
  simp [eval]

lemma eval_smul (k : ℤ) (p : Poly) : eval G (smul k p) y = k * eval G p y := by
  induction p with
  | nil => simp [eval, smul]
  | cons t p ih =>
    simp only [eval, smul, List.map_cons, List.sum_cons, Int.cast_mul] at ih ⊢
    rw [ih]; ring

lemma eval_mul (p q : Poly) : eval G (mul p q) y = eval G p y * eval G q y := by
  have step (s : ℤ × List Pair) : eval G (q.map fun t ↦ (s.1 * t.1, s.2 ++ t.2)) y =
      s.1 * pairProd G s.2 y * eval G q y := by
    induction q with
    | nil => simp [eval]
    | cons t q ih =>
      simp only [eval, List.map_cons, List.sum_cons, Int.cast_mul] at ih ⊢
      rw [ih]
      simp only [pairProd, List.map_append, List.prod_append]
      ring
  induction p with
  | nil => simp [eval, mul]
  | cons s p ih =>
    have : mul (s :: p) q = (q.map fun t ↦ (s.1 * t.1, s.2 ++ t.2)) ++ mul p q := rfl
    rw [this, eval_append, ih, step]
    simp only [eval, List.map_cons, List.sum_cons]
    ring

lemma eval_pattern (base avoid : List Pair) : eval G (pattern base avoid) y =
    pairProd G base y *
      (avoid.map fun e ↦ 1 - G.c (y (place e.1)) (y (place e.2))).prod := by
  have : eval G ((avoid.map free).foldr mul [(1, [])]) y =
      (avoid.map fun e ↦ 1 - G.c (y (place e.1)) (y (place e.2))).prod := by
    induction avoid with
    | nil => simp [eval, pairProd]
    | cons e l ih =>
      rw [List.map_cons, List.foldr_cons, eval_mul, ih, List.map_cons, List.prod_cons]
      congr 1
      simp [eval, free, pairProd]
      ring
  rw [pattern, eval_mul, this]
  simp [eval]

lemma eval_pattern_nonneg (base avoid : List Pair) : 0 ≤ eval G (pattern base avoid) y := by
  rw [eval_pattern]
  refine mul_nonneg (List.prod_nonneg fun a ha ↦ ?_) (List.prod_nonneg fun a ha ↦ ?_)
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha
    exact G.c_nonneg _ _
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha
    exact sub_nonneg.mpr (G.c_le_one _ _)

lemma below_iff {b : ℕ} {p : Poly} :
    below b p = true ↔ ∀ t ∈ p, ∀ e ∈ t.2, e.1 < b ∧ e.2 < b := by
  simp only [below, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq]

lemma eval_flatMap {ι : Type*} (l : List ι) (f : ι → Poly) :
    eval G (l.flatMap f) y = (l.map fun i ↦ eval G (f i) y).sum := by
  induction l with
  | nil => simp [eval]
  | cons i l ih => rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons]

end Poly

lemma sum_map_range' (f : ℕ → ℝ) (a k : ℕ) :
    ((List.range' a k).map f).sum = ∑ r : Fin k, f (a + r) := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range'_concat, ih, Fin.sum_univ_castSucc]

lemma allBelow_iff {k : ℕ} {f : ℕ → Bool} : allBelow k f = true ↔ ∀ i < k, f i = true := by
  induction k with
  | zero => simp [allBelow]
  | succ k ih => rw [allBelow, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

/-- The sum of the means of the polynomials of a list. -/
noncomputable def meanSum (l : List Poly) : ℝ := (l.map fun p ↦ G.mean (eval G p)).sum

/-- The value of `slackPoly`. -/
lemma eval_slackPoly (i : Fin 2) {p : Option ℕ} (y : Place n → V) :
    eval G (slackPoly n i p) y =
      G.slack (RowSystem.label y (p.map place)) (fun r ↦ y (2, r, i)) := by
  rcases p with _ | p
  · simp [slackPoly, eval, pairProd, RowSystem.slack, RowSystem.label]
  have h (r : Fin n) : (place (2 * n * 2 + 2 * r + i) : Place n) = (2, r, i) :=
    place_placeNum (2, r, i)
  have h1 (r : Fin n) : eval G (bif Nat.beq r (rowOf n p) then [] else
      [(-2, [(p, 2 * n * 2 + 2 * r + i)])]) y =
        -2 * if r = (place p : Place n).2.1 then 0 else G.c (y (place p)) (y (2, r, i)) := by
    have e : (r = (place p : Place n).2.1) ↔ Nat.beq r (rowOf n p) = true := by
      rw [Nat.beq_eq, Fin.ext_iff]
      rfl
    cases hb : Nat.beq r (rowOf n p)
    · rw [ite_eq_right (by rw [e, hb]; simp)]
      simp [eval, pairProd, h]
    · rw [ite_eq_left (e.mpr hb)]
      simp [eval]
  have h2 : eval G (slackPoly n i (some p)) y = 1 + eval G ((List.range' 0 n).flatMap fun r ↦
      bif Nat.beq r (rowOf n p) then [] else [(-2, [(p, 2 * n * 2 + 2 * r + i)])]) y := by
    simp [slackPoly, eval, pairProd]
  rw [h2, Poly.eval_flatMap, sum_map_range']
  simp only [Nat.zero_add, h1, ← mul_sum]
  simp only [RowSystem.slack, RowSystem.label, Option.map_some, Option.elim_some]
  ring

/-- **The terms are nonnegative.** -/
lemma Term.mean_nonneg (half : G.Half) {t : Term} (h : t.valid n = true) :
    0 ≤ G.mean (eval G (t.poly n)) := by
  simp only [valid, Bool.and_eq_true, Poly.below_iff, Option.all_eq_true, Nat.blt_eq] at h
  obtain ⟨h, h0, h1⟩ := h
  have part {p : ℕ} (hp : p < 4 * n) : (place p : Place n).1 ≠ 2 := fun e ↦ by
    have := place_fst (n := n) (p := p) (k := 2) (by linarith) (by norm_num)
    rw [e] at this
    exact absurd this (by decide)
  have two {p : Option ℕ} (hp : ∀ a ∈ p, a < 4 * n) :
      ∀ a ∈ p.map (place : ℕ → Place n), a.1 ≠ 2 := by
    rcases p with _ | p
    · simp
    · rintro _ ⟨rfl⟩
      exact part (hp p rfl)
  have e : eval G (t.poly n) = fun y ↦ eval G (Poly.pattern t.base t.avoid) y *
      (G.slack (RowSystem.label y (t.slack₀.map place)) (fun r ↦ y (2, r, 0)) *
        G.slack (RowSystem.label y (t.slack₁.map place)) (fun r ↦ y (2, r, 1))) := by
    funext y
    rw [poly, Poly.eval_mul, Poly.eval_mul]
    exact congrArg₂ _ rfl (congrArg₂ _ (eval_slackPoly G 0 y) (eval_slackPoly G 1 y))
  rw [e]
  refine G.mean_slack_nonneg half (fun y ↦ Poly.eval_pattern_nonneg G y _ _) (fun a b c c' ↦ ?_)
    (two h0) (two h1)
  have same {p : ℕ} (hp : p < 4 * n) : join a b c (place p) = join a b c' (place p) := by
    have := part hp
    generalize (place p : Place n) = x at this
    obtain ⟨s, r⟩ := x
    fin_cases s <;> first | rfl | exact absurd rfl this
  unfold eval pairProd
  refine congrArg _ (List.map_congr_left fun t ht ↦ congrArg _ (congrArg _
    (List.map_congr_left fun e he ↦ ?_)))
  rw [same (h t ht e he).1, same (h t ht e he).2]

/-! ### Comparison of coefficients -/

open scoped Classical in
/-- The product of `c` over a set of pairs. -/
noncomputable def maskValue (M : ℕ) (y : Place n → V) : ℝ :=
  if ∀ i, M.testBit i = true → G.c (y (place (i / (6 * n)))) (y (place (i % (6 * n)))) = 1
  then 1 else 0

lemma c_code {p q : ℕ} (hp : p < 6 * n) (hq : q < 6 * n) (y : Place n → V) :
    G.c (y (place (code n p q / (6 * n)))) (y (place (code n p q % (6 * n)))) =
      G.c (y (place p)) (y (place q)) := by
  have : code n p q = bif Nat.ble p q then 6 * n * p + q else 6 * n * q + p := rfl
  rw [this]
  cases Nat.ble p q
  · rw [Bool.cond_false, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hp,
      Nat.mod_eq_of_lt hp, add_zero]
    exact G.c_symm _ _
  · rw [Bool.cond_true, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hq,
      Nat.mod_eq_of_lt hq, add_zero]

lemma maskValue_lor (M i : ℕ) (y : Place n → V) : maskValue G (M ||| 1 <<< i) y =
    G.c (y (place (i / (6 * n)))) (y (place (i % (6 * n)))) * maskValue G M y := by
  let P (j : ℕ) : Prop := G.c (y (place (j / (6 * n)))) (y (place (j % (6 * n)))) = 1
  have : (∀ j, (M ||| 1 <<< i).testBit j = true → P j) ↔
      P i ∧ ∀ j, M.testBit j = true → P j := by
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨h i (.inr rfl), fun j hj ↦ h j (.inl hj)⟩,
      fun h j hj ↦ hj.elim (h.2 j) fun e ↦ e ▸ h.1⟩
  unfold maskValue
  split_ifs with h1 h2 h2
  · rw [show G.c (y (place (i / (6 * n)))) (y (place (i % (6 * n)))) = 1 from (this.mp h1).1,
      one_mul]
  · exact absurd (this.mp h1).2 h2
  · have h : G.c (y (place (i / (6 * n)))) (y (place (i % (6 * n)))) = 0 ∨ P i := G.c_eq _ _
    rw [h.resolve_right fun h ↦ h1 (this.mpr ⟨h, h2⟩), zero_mul]
  · rw [mul_zero]

lemma maskValue_maskOf {x : ℕ} {σ : Equiv.Perm (Place n)}
    (hσ : ∀ p < 6 * n, digit x p < 6 * n ∧ place (digit x p) = σ (place p))
    {L : List Pair} (hL : ∀ e ∈ L, e.1 < 6 * n ∧ e.2 < 6 * n) (y : Place n → V) :
    maskValue G (maskOf n x L) y = pairProd G L (y ∘ σ) := by
  induction L with
  | nil => simp [maskValue, maskOf, pairProd]
  | cons e L ih =>
    obtain ⟨hp, hq⟩ := hL e List.mem_cons_self
    change maskValue G (_ ||| 1 <<< _) y = _
    rw [maskValue_lor, ih fun e h ↦ hL e (.tail _ h), c_code G (hσ _ hp).1 (hσ _ hq).1]
    simp [pairProd, (hσ _ hp).2, (hσ _ hq).2]

/-- If a number in base `B` with small digits of both signs is zero, all digits are zero. -/
lemma digits_eq_zero {B : ℤ} {k : ℕ} {a : ℕ → ℤ} (ha : ∀ i, |a i| < B)
    (h : ∑ i ∈ range k, a i * B ^ i = 0) : ∀ i < k, a i = 0 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have hB : 0 < B := (abs_nonneg _).trans_lt (ha 0)
    have e : ∑ i ∈ range k, a (i + 1) * B ^ (i + 1) = B * ∑ i ∈ range k, a (i + 1) * B ^ i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
    rw [sum_range_succ', e, pow_zero, mul_one] at h
    have h0 : a 0 = 0 := Int.eq_zero_of_abs_lt_dvd
      ⟨-∑ i ∈ range k, a (i + 1) * B ^ i, by linarith⟩ (ha 0)
    rw [h0, add_zero] at h
    have := ih (fun i ↦ ha (i + 1)) ((mul_eq_zero.mp h).resolve_left hB.ne')
    rintro (_ | i) hi
    exacts [h0, this i (by omega)]

namespace Frame

variable {F : Frame n}

/-- The permutation number `j` as a permutation of the places. -/
lemma exists_perm {j : ℕ} (h : F.permValid j = true) :
    ∃ (σ : Equiv.Perm (Place n)) (τ : Equiv.Perm (Fin n)), (∀ a, (σ a).2.1 = τ a.2.1) ∧
      ∀ p < 6 * n, digit (F.places.get j) p < 6 * n ∧
        place (digit (F.places.get j) p) = σ (place p) := by
  simp only [permValid, Bool.and_eq_true, allBelow_iff, Nat.blt_eq, Nat.beq_eq] at h
  let σ (a : Place n) : Place n := place (digit (F.places.get j) (placeNum a))
  let τ (r : Fin n) : Fin n := (σ (0, r, 0)).2.1
  have hσ : Function.Injective σ := fun a b hab ↦ by
    have ha := h _ (placeNum_lt a)
    have hb := h _ (placeNum_lt b)
    have e := congrArg placeNum hab
    simp only [σ, placeNum_place ha.1, placeNum_place hb.1] at e
    have := ha.2.1.symm.trans ((congrArg (digit (F.placesInv.get j)) e).trans hb.2.1)
    rw [← place_placeNum a, this, place_placeNum]
  have hσ' := Finite.injective_iff_bijective.mp hσ
  have key (p : ℕ) : ((place p : Place n).2.1 : ℕ) = rowOf n p := rfl
  have first (a : Place n) : 2 * rowOf n (placeNum a) = placeNum (0, a.2.1, 0) := by
    rw [← key, place_placeNum]
    simp [placeNum]
  have hrow (a : Place n) : (σ a).2.1 = τ a.2.1 := by
    have h1 := (h _ (placeNum_lt a)).2.2
    change rowOf n _ = rowOf n (digit _ (2 * rowOf n (placeNum a))) at h1
    rw [first a] at h1
    exact Fin.ext ((key _).trans (h1.trans (key _).symm))
  have hτ : Function.Surjective τ := fun r ↦ by
    obtain ⟨a, ha⟩ := hσ'.2 (0, r, 0)
    exact ⟨a.2.1, by rw [← hrow, ha]⟩
  refine ⟨Equiv.ofBijective σ hσ', Equiv.ofBijective τ (Finite.surjective_iff_bijective.mp hτ),
    hrow, fun p hp ↦ ⟨(h p hp).1, ?_⟩⟩
  simp only [Equiv.ofBijective_apply, σ, placeNum_place hp]

/-- The collected coefficients `a` of the representatives. -/
lemma exists_coeff (hF : ∀ j < F.numPerms, F.permValid j = true) (p : Poly) (w : ℕ)
    (hp : p.below (6 * n) = true) (h : F.matched p w = true) :
    ∃ a : ℕ → ℤ, (F.total Int.toNat p w : ℤ) - F.total (fun a ↦ (-a).toNat) p w =
        ∑ i ∈ range F.numReps, a i * (2 ^ F.digitBits) ^ i ∧
      (∀ i, |a i| ≤ p.size) ∧
      G.mean (eval G p) = ∑ i ∈ range F.numReps, a i * G.mean (maskValue G (F.reps.get i)) := by
  induction p generalizing w with
  | nil => exact ⟨0, by simp [total], by simp [Poly.size], by simp [eval, RowSystem.mean]⟩
  | cons t p ih =>
    simp only [matched, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨hi, hj, hm⟩, h⟩ := h
    rw [Poly.below_iff] at hp
    obtain ⟨a, h1, h2, h3⟩ := ih _ (Poly.below_iff.mpr fun t ht ↦ hp t (.tail _ ht)) h
    obtain ⟨σ, τ, hτ, hσ⟩ := exists_perm (hF _ hj)
    have value : G.mean (maskValue G (F.reps.get (Nat.mod w 4096))) = G.mean (pairProd G t.2) := by
      rw [← hm, ← G.mean_comp σ τ hτ (pairProd G t.2)]
      exact congrArg _ (funext fun y ↦ maskValue_maskOf G hσ (hp t List.mem_cons_self) y)
    generalize hw : Nat.mod w 4096 = k at *
    have hk : k ∈ range F.numReps := mem_range.mpr hi
    refine ⟨fun i ↦ (if i = k then t.1 else 0) + a i, ?_, fun i ↦ ?_, ?_⟩
    · have total_cons (f : ℤ → ℕ) : (F.total f (t :: p) w : ℤ) =
          f t.1 * (2 ^ F.digitBits) ^ k + F.total f p (Nat.div w 16777216) := by
        change ((f t.1 <<< (F.digitBits * Nat.mod w 4096) + F.total f p _ : ℕ) : ℤ) = _
        rw [hw, Nat.shiftLeft_eq, pow_mul]
        push_cast
        rfl
      have hz : ((t.1.toNat : ℕ) : ℤ) - ((-t.1).toNat : ℕ) = t.1 := Int.toNat_sub_toNat_neg t.1
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', hk, ite_true, ← h1]
      rw [total_cons, total_cons]
      linear_combination (2 ^ F.digitBits) ^ k * hz
    · have : ((Poly.size (t :: p) : ℕ) : ℤ) = |t.1| + Poly.size p := by
        change ((t.1.natAbs + Poly.size p : ℕ) : ℤ) = _
        push_cast
        rfl
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add ?_ (h2 i))
      split_ifs <;> simp
    · simp only [Int.cast_add, Int.cast_ite, Int.cast_zero, add_mul, sum_add_distrib, ite_mul,
        zero_mul, sum_ite_eq', hk, ite_true, ← h3, value]
      rw [← G.mean_mul_left, ← G.mean_add]
      exact congrArg _ (funext fun y ↦ by simp [eval])

/-- **Soundness of the check.** -/
theorem meanSum_eq_zero (hF : F.valid = true) {l : List Poly} {W : List ℕ}
    (h : F.check l W = true) : meanSum G l = 0 := by
  simp only [check, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨hm, hs, hv⟩ := h
  simp only [valid, allBelow_iff] at hF
  obtain ⟨a, h1, h2, h3⟩ : ∃ a : ℕ → ℤ,
      (F.totals Int.toNat l W : ℤ) - F.totals (fun a ↦ (-a).toNat) l W =
        ∑ i ∈ range F.numReps, a i * (2 ^ F.digitBits) ^ i ∧
      (∀ i, |a i| ≤ sizes l) ∧
      meanSum G l = ∑ i ∈ range F.numReps, a i * G.mean (maskValue G (F.reps.get i)) := by
    clear hs hv
    induction l generalizing W with
    | nil => exact ⟨0, by simp [totals], by simp [sizes], by simp [meanSum]⟩
    | cons p l ih =>
      simp only [allMatched, Bool.and_eq_true] at hm
      obtain ⟨a, h1, h2, h3⟩ := exists_coeff G hF p _ hm.1.1 hm.1.2
      obtain ⟨b, k1, k2, k3⟩ := ih hm.2
      have e (f : ℤ → ℕ) : (F.totals f (p :: l) W : ℤ) =
          F.total f p (W.headD 0) + F.totals f l W.tail := by
        change ((F.total f p _ + F.totals f l _ : ℕ) : ℤ) = _
        push_cast
        rfl
      refine ⟨fun i ↦ a i + b i, ?_, fun i ↦ ?_, ?_⟩
      · simp only [e, add_mul, sum_add_distrib, ← h1, ← k1]
        ring
      · change _ ≤ ((p.size + sizes l : ℕ) : ℤ)
        push_cast
        exact (abs_add_le _ _).trans (add_le_add (h2 i) (k2 i))
      · have : meanSum G (p :: l) = G.mean (eval G p) + meanSum G l := by simp [meanSum]
        rw [this, h3, k3, ← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [hv, sub_self] at h1
  have := digits_eq_zero (B := 2 ^ F.digitBits)
    (fun i ↦ (h2 i).trans_lt (by exact_mod_cast hs)) h1.symm
  rw [h3]
  exact sum_eq_zero fun i hi ↦ by rw [this i (mem_range.mp hi)]; simp

end Frame

end ClearRows

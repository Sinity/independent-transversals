import Mathlib.Tactic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Sums over sets of rows, and the polynomial step

`l ≥ 2` and `b = u / l` are the two eigenvalues of the ring: a row may stay empty with the weight
`l + b - 2`. In a path of `n` rows, half a row at the end is hit with probability `b - del l b n`.
The certificate `margin` is the only place where the bound `l ≥ 2` is really used. The general
lemmas on `coeff` and `poly` are those for hard conflicts in `lean-two-inequalities/Activity`.
-/

open Finset
namespace EmptyRows

section sums
variable {ι : Type*} [DecidableEq ι]

noncomputable def coeff (s : Finset ι) (u : ι → ℝ) (W : Finset ι → ℝ) (j : ℕ) : ℝ :=
  ∑ A ∈ s.powersetCard j, (∏ i ∈ A, u i) * W A

/-- Count a pointed set either before or after erasing its point. -/
theorem pointed (s : Finset ι) (j : ℕ) (f : Finset ι → ℝ) :
    ((j : ℝ) + 1) * (∑ B ∈ s.powersetCard (j+1), f B) =
      ∑ A ∈ s.powersetCard j, ∑ i ∈ s \ A, f (insert i A) := by
  trans ∑ B ∈ s.powersetCard (j+1), ∑ _i ∈ B, f B
  · rw [mul_sum]
    refine sum_congr rfl fun B hB => ?_
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hB).2, Nat.cast_add, Nat.cast_one]
  rw [sum_sigma' (σ := fun _ => ι), sum_sigma' (σ := fun _ => ι)]
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨B,i⟩ hp
    obtain ⟨hB, hi⟩ := mem_sigma.mp hp
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset i B).trans hs, by
      change (B.erase i).card = j
      rw [card_erase_of_mem hi, hc, Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨hs hi, notMem_erase i B⟩⟩
  · rintro ⟨A,i⟩ hp
    obtain ⟨hA, hi⟩ := mem_sigma.mp hp
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
    obtain ⟨his,hia⟩ := mem_sdiff.mp hi
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset his hs, by
      change (insert i A).card = j + 1
      rw [card_insert_of_notMem hia, hc]⟩, mem_insert_self i A⟩
  · rintro ⟨B,i⟩ hp
    have hi : i ∈ B := (mem_sigma.mp hp).2
    simp only [insert_erase hi]
  · rintro ⟨A,i⟩ hp
    have hi : i ∉ A := (mem_sdiff.mp (mem_sigma.mp hp).2).2
    simp only [erase_insert hi]
  · rintro ⟨B,i⟩ hp
    have hi : i ∈ B := (mem_sigma.mp hp).2
    simp only [insert_erase hi]

variable {s : Finset ι} {u : ι → ℝ} {W : Finset ι → ℝ} {L : ℝ}

omit [DecidableEq ι] in
theorem coeff_nonneg (hu : ∀ i ∈ s, 0 ≤ u i) (hw : ∀ A ⊆ s, 0 ≤ W A) (j : ℕ) :
    0 ≤ coeff s u W j := by
  refine sum_nonneg fun A hA => ?_
  have hs := (mem_powersetCard.mp hA).1
  exact mul_nonneg (prod_nonneg fun i hi => hu i (hs hi)) (hw A hs)

/-- Uncapped contraction, including levels beyond the size of the ground set. -/
theorem contraction (hu : ∀ i ∈ s, 0 ≤ u i) (hm : ∑ i ∈ s, u i ≤ 1)
    (hw : ∀ A ⊆ s, 0 ≤ W A) (hL : 0 ≤ L)
    (hd : ∀ A ⊆ s, ∀ i ∈ s, i ∉ A → W (insert i A) ≤ L * W A) (j : ℕ) :
    ((j : ℝ) + 1) * coeff s u W (j+1) ≤ L * coeff s u W j := by
  unfold coeff
  rw [pointed, mul_sum]
  refine sum_le_sum fun A hA => ?_
  have hs := (mem_powersetCard.mp hA).1
  have hp : 0 ≤ ∏ i ∈ A, u i := prod_nonneg fun i hi => hu i (hs hi)
  have hr : ∑ i ∈ s \ A, u i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i hi _ => hu i hi)).trans hm
  calc
    _ ≤ ∑ i ∈ s \ A, u i * (L * ((∏ k ∈ A, u k) * W A)) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨his, hia⟩ := mem_sdiff.mp hi
      rw [prod_insert hia]
      exact (mul_le_mul_of_nonneg_left (hd A hs i his hia)
        (mul_nonneg (hu i his) hp)).trans_eq (by ac_rfl)
    _ = (∑ i ∈ s \ A, u i) * (L * ((∏ k ∈ A, u k) * W A)) := (sum_mul ..).symm
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hL (mul_nonneg hp (hw A hs))) hr

theorem coeff_two (s : Finset ι) (u : ι → ℝ) (W : Finset ι → ℝ) :
    2 * coeff s u W 2 = ∑ i ∈ s, u i * ∑ k ∈ s.erase i, u k * W (insert k {i}) := by
  have h := pointed s 1 fun B => (∏ i ∈ B, u i) * W B
  norm_num at h
  rw [coeff, h, powersetCard_one, sum_map]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.Embedding.coeFn_mk, sdiff_singleton_eq_erase, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [prod_insert (by simpa using ne_of_mem_erase hk), prod_singleton]
  ring

/-- The partition sum when the vacancy of every `i` is increased by `t * u i`. -/
noncomputable def poly (s : Finset ι) (u : ι → ℝ) (W : Finset ι → ℝ) (t : ℝ) : ℝ :=
  ∑ B ∈ s.powerset, (∏ i ∈ B, t * u i) * W B

omit [DecidableEq ι] in
theorem coeff_of_card_lt (s : Finset ι) (u : ι → ℝ) (W : Finset ι → ℝ) {j : ℕ} (h : #s < j) :
    coeff s u W j = 0 := by
  rw [coeff, powersetCard_eq_empty.mpr h, sum_empty]

omit [DecidableEq ι] in
theorem poly_eq (s : Finset ι) (u : ι → ℝ) (W : Finset ι → ℝ) (t : ℝ) :
    poly s u W t = ∑ j ∈ range (#s + 3), coeff s u W j * t^j := by
  have e : ∑ j ∈ range (#s + 3), coeff s u W j * t^j =
      ∑ j ∈ range (#s + 1), coeff s u W j * t^j := by
    refine (sum_subset (range_mono (by omega)) fun j _ hj => ?_).symm
    rw [coeff_of_card_lt s u W (by simpa using hj), zero_mul]
  rw [e, poly, sum_powerset]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff, sum_mul]
  refine sum_congr rfl fun B hB => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hB).2]
  ring

/-- A geometric bound for a part of a sum. -/
theorem geom_part {f : ℕ → ℝ} {q : ℝ} {k : ℕ} (hf : ∀ j, 0 ≤ f j)
    (h : ∀ j, k ≤ j → f (j+1) ≤ q * f j) {N : ℕ} (hN : k ≤ N) :
    (1-q) * ∑ j ∈ Ico k N, f j ≤ f k := by
  have key : (1-q) * ∑ j ∈ Ico k N, f j + f N ≤ f k := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [sum_Ico_succ_top hN]
      linarith [h N hN]
  linarith [hf N]

theorem le_one_of_mul {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hb1

theorem prod_shift (B : Finset ι) {f u : ι → ℝ} (hf : ∀ k, f k ≤ 1)
    (hu : ∀ k, 0 ≤ u k) :
    ∏ k ∈ B, max (f k) 0 - ∑ k ∈ B, u k ≤ ∏ k ∈ B, max (f k - u k) 0 ∧
      0 ≤ ∏ k ∈ B, max (f k - u k) 0 ∧ ∏ k ∈ B, max (f k - u k) 0 ≤ 1 ∧
      0 ≤ ∏ k ∈ B, max (f k) 0 ∧ ∏ k ∈ B, max (f k) 0 ≤ 1 := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert k B hk ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    simp only [prod_insert hk, sum_insert hk]
    have a1 : max (f k) 0 ≤ 1 := max_le (hf k) zero_le_one
    have a0 : 0 ≤ max (f k) 0 := le_max_right _ _
    have b0 : 0 ≤ max (f k - u k) 0 := le_max_right _ _
    have b1 : max (f k - u k) 0 ≤ 1 := max_le (by linarith [hf k, hu k]) zero_le_one
    have ab : max (f k) 0 - u k ≤ max (f k - u k) 0 := by
      rcases max_cases (f k) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact le_max_left _ _
      · linarith [hu k]
    refine ⟨?_, mul_nonneg b0 h2, le_one_of_mul b1 h2 h3, mul_nonneg a0 h4, le_one_of_mul a1 h4 h5⟩
    have c1 : max (f k) 0 * ∏ k ∈ B, max (f k) 0 - max (f k - u k) 0 * ∏ k ∈ B, max (f k) 0
        ≤ u k := by
      rw [← sub_mul]
      exact (mul_le_mul_of_nonneg_right (by linarith) h4).trans (mul_le_of_le_one_right (hu k) h5)
    have hS : 0 ≤ ∑ k ∈ B, u k := sum_nonneg fun k _ => hu k
    have c2 : max (f k - u k) 0 * ∏ k ∈ B, max (f k) 0 -
        max (f k - u k) 0 * ∏ k ∈ B, max (f k - u k) 0 ≤ ∑ k ∈ B, u k := by
      rw [← mul_sub]
      exact (mul_le_mul_of_nonneg_left (by linarith) b0).trans (mul_le_of_le_one_left hS b1)
    linarith

/-- The spare capacity after deleting one row. -/
theorem room_scalar {g g' b x Q Q' ℓ V : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hgg : g ≤ g' + ℓ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hbx : b ≤ x) (hx : x ≤ 2) (hQ0 : 0 ≤ Q') (hQ1 : Q' ≤ 1)
    (hQ : Q - V ≤ Q') (hℓ : 0 ≤ ℓ) (hV : 0 ≤ V) :
    g*(b*Q) - x*(g'*Q') - 2*ℓ ≤ V := by
  have hx0 : 0 ≤ x := hb0.trans hbx
  have h1 : (g-ℓ)*(x*Q') ≤ g'*(x*Q') := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : ℓ*(x*Q') ≤ ℓ*2 :=
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hx0 hQ1).trans hx) hℓ
  have h3 : g*(b*Q') ≤ g*(x*Q') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbx hQ0) hg0
  have h4 : g*(b*(Q-Q')) ≤ V := by
    have : g*(b*(Q-Q')) ≤ g*(b*V) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hb0) hg0
    refine this.trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hV (le_one_of_mul hg1 hb0 hb1)
  linarith

end sums

/-! ### The parameters -/

/-- The strength `u`, and the two eigenvalues `l` and `b` of the ring. -/
structure Par (u l b : ℝ) : Prop where
  pos : 0 < u
  le : u ≤ 1
  two : 2 ≤ l
  mul : b * l = u

namespace Par
variable {u l b : ℝ} (h : Par u l b)
include h

theorem l_pos : 0 < l := by linarith [h.two]

theorem b_pos : 0 < b := by
  by_contra hb
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hb) h.l_pos.le
  linarith [h.mul, h.pos]

theorem two_b : 2*b ≤ u := by
  have := mul_le_mul_of_nonneg_left h.two h.b_pos.le
  linarith [h.mul]

theorem b_half : b ≤ 1/2 := by linarith [h.two_b, h.le]

theorem sq_b : 4*b^2 ≤ u := by
  nlinarith [h.two_b, h.b_half, h.b_pos]

end Par

/-- The correction for a path of `n` rows, by its recursion. -/
noncomputable def del (l b : ℝ) : ℕ → ℝ
  | 0 => b
  | n+1 => b * del l b n / (l + del l b n)

section del
variable {u l b : ℝ} (h : Par u l b)
include h

theorem del_pos (n : ℕ) : 0 < del l b n := by
  have := h.l_pos
  have := h.b_pos
  induction n with
  | zero => simpa [del]
  | succ n ih => unfold del; positivity

theorem del_rel (n : ℕ) : del l b (n+1) * (l + del l b n) = b * del l b n := by
  have := del_pos h n
  have := h.l_pos
  rw [del, div_mul_cancel₀]
  positivity

theorem del_anti : Antitone (del l b) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h1 := del_pos h n
  have h2 := h.l_pos
  rw [del, div_le_iff₀ (by positivity)]
  nlinarith [h.b_half, h.two]

theorem del_one : del l b 1 * (l + b) = b^2 := by
  have := del_rel h 0
  simp only [del] at this ⊢
  linarith

theorem del_closed (n : ℕ) : del l b n * (1 - (b/l)^(n+1)) = (l - b) * (b/l)^(n+1) := by
  have hl := h.l_pos.ne'
  induction n with
  | zero => simp only [del, zero_add, pow_one]; field_simp
  | succ n ih =>
    have hd := del_pos h n
    have hp : l + del l b n ≠ 0 := by have := h.l_pos; positivity
    rw [del, div_mul_eq_mul_div, div_eq_iff hp, pow_succ (b/l) (n+1)]
    set q := (b/l)^(n+1)
    have e : b/l*l = b := by field_simp
    linear_combination b * ih - (del l b n * q + (l-b)*q) * e

/-- The second correction in terms of `x = 1 / l`. -/
theorem del_two : del l b 2 = u^3*(1/l)^5 / (1 + u*(1/l)^2 + u^2*(1/l)^4) := by
  have hl := h.l_pos
  have hb := h.b_pos
  have hu := h.mul
  have h1 : del l b 1 = b^2/(l+b) := by rw [eq_div_iff (by positivity)]; exact del_one h
  have h0 : l + b ≠ 0 := by positivity
  rw [del, h1, ← hu]
  field_simp

end del

/-- The numerator of the certificate is positive on `[0, 1] × [0, 1/2]`. -/
theorem numerator {u x : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 ≤ x) (hx2 : x ≤ 1/2) :
    0 ≤ 24*u^4*x^9 + 6*u^3*x^8 + 4*u^3*x^7 - 4*u^3*x^5 + 9*u^2*x^6 - 35*u^2*x^5 + 12*u^2*x^4
      - 4*u^2*x^3 + 3*u*x^4 - 3*u*x^3 + 12*u*x^2 - 4*u*x + 6*x^2 - 27*x + 12 := by
  have hv : 0 ≤ 1-u := by linarith
  have hy : 0 ≤ 1-2*x := by linarith
  have e : 24*u^4*x^9 + 6*u^3*x^8 + 4*u^3*x^7 - 4*u^3*x^5 + 9*u^2*x^6 - 35*u^2*x^5 + 12*u^2*x^4
      - 4*u^2*x^3 + 3*u*x^4 - 3*u*x^3 + 12*u*x^2 - 4*u*x + 6*x^2 - 27*x + 12 =
      44*(u^4*x^9) + 2706*(u^4*x^8*(1-2*x)) + 10482*(u^4*x^7*(1-2*x)^2) +
      18217*(u^4*x^6*(1-2*x)^3) + 18395*(u^4*x^5*(1-2*x)^4) + 11747*(u^4*x^4*(1-2*x)^5) +
      4837*(u^4*x^3*(1-2*x)^6) + 1250*(u^4*x^2*(1-2*x)^7) + 185*(u^4*x*(1-2*x)^8) +
      12*(u^4*(1-2*x)^9) + 492*(u^3*(1-u)*x^9) + 11838*(u^3*(1-u)*x^8*(1-2*x)) +
      43360*(u^3*(1-u)*x^7*(1-2*x)^2) + 74634*(u^3*(1-u)*x^6*(1-2*x)^3) +
      75172*(u^3*(1-u)*x^5*(1-2*x)^4) + 47877*(u^3*(1-u)*x^4*(1-2*x)^5) +
      19639*(u^3*(1-u)*x^3*(1-2*x)^6) + 5052*(u^3*(1-u)*x^2*(1-2*x)^7) +
      744*(u^3*(1-u)*x*(1-2*x)^8) + 48*(u^3*(1-u)*(1-2*x)^9) + 888*(u^2*(1-u)^2*x^9) +
      18140*(u^2*(1-u)^2*x^8*(1-2*x)) + 66126*(u^2*(1-u)^2*x^7*(1-2*x)^2) +
      114073*(u^2*(1-u)^2*x^6*(1-2*x)^3) + 114979*(u^2*(1-u)^2*x^5*(1-2*x)^4) +
      73113*(u^2*(1-u)^2*x^4*(1-2*x)^5) + 29891*(u^2*(1-u)^2*x^3*(1-2*x)^6) +
      7656*(u^2*(1-u)^2*x^2*(1-2*x)^7) + 1122*(u^2*(1-u)^2*x*(1-2*x)^8) +
      72*(u^2*(1-u)^2*(1-2*x)^9) + 416*(u*(1-u)^3*x^9) + 11696*(u*(1-u)^3*x^8*(1-2*x)) +
      44192*(u*(1-u)^3*x^7*(1-2*x)^2) + 77144*(u*(1-u)^3*x^6*(1-2*x)^3) +
      78026*(u*(1-u)^3*x^5*(1-2*x)^4) + 49583*(u*(1-u)^3*x^4*(1-2*x)^5) +
      20213*(u*(1-u)^3*x^3*(1-2*x)^6) + 5156*(u*(1-u)^3*x^2*(1-2*x)^7) +
      752*(u*(1-u)^3*x*(1-2*x)^8) + 48*(u*(1-u)^3*(1-2*x)^9) + 2688*((1-u)^4*x^8*(1-2*x)) +
      10944*((1-u)^4*x^7*(1-2*x)^2) + 19488*((1-u)^4*x^6*(1-2*x)^3) +
      19824*((1-u)^4*x^5*(1-2*x)^4) + 12600*((1-u)^4*x^4*(1-2*x)^5) +
      5124*((1-u)^4*x^3*(1-2*x)^6) + 1302*((1-u)^4*x^2*(1-2*x)^7) + 189*((1-u)^4*x*(1-2*x)^8)
      + 12*((1-u)^4*(1-2*x)^9) := by ring
  rw [e]
  positivity

/-- An exact certificate for the terms of degree two and more. -/
theorem margin {u l b : ℝ} (h : Par u l b) :
    0 ≤ (u-b)^2 - ((1-b) + del l b 2)*b^2 - 2*(b*(l+b))*del l b 2
      - (((1-b) + del l b 2)*b^3 + (u-b)^3) * (4 / (3*(4*(l-b) - 1))) := by
  have hl := h.l_pos
  obtain ⟨x, hx⟩ : ∃ x, x = 1/l := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx2 : x ≤ 1/2 := by rw [hx]; exact one_div_le_one_div_of_le (by norm_num) h.two
  have hlx : l = 1/x := by rw [hx]; field_simp
  have hbx : b = u*x := by rw [hx, ← h.mul]; field_simp
  have hu := h.pos
  have hu1 := h.le
  rw [del_two h, ← hx, hbx, hlx]
  have hux : u*x^2 ≤ 1/4 := by nlinarith
  have hD : 0 < 4 - 4*u*x^2 - x := by nlinarith
  have hS : 0 < 1 + u*x^2 + u^2*x^4 := by positivity
  have e : 4 / (3*(4*(1/x - u*x) - 1)) = 4*x / (3*(4 - 4*u*x^2 - x)) := by
    have : 3*(4*(1/x - u*x) - 1) = 3*(4 - 4*u*x^2 - x)/x := by field_simp
    rw [this, div_div_eq_mul_div]
  have key : (u-u*x)^2 - ((1-u*x) + u^3*x^5/(1+u*x^2+u^2*x^4))*(u*x)^2
      - 2*(u*x*(1/x+u*x))*(u^3*x^5/(1+u*x^2+u^2*x^4))
      - (((1-u*x) + u^3*x^5/(1+u*x^2+u^2*x^4))*(u*x)^3 + (u-u*x)^3)
        * (4*x / (3*(4 - 4*u*x^2 - x))) =
      u^2 * (24*u^4*x^9 + 6*u^3*x^8 + 4*u^3*x^7 - 4*u^3*x^5 + 9*u^2*x^6 - 35*u^2*x^5 + 12*u^2*x^4
        - 4*u^2*x^3 + 3*u*x^4 - 3*u*x^3 + 12*u*x^2 - 4*u*x + 6*x^2 - 27*x + 12) /
        ((1+u*x^2+u^2*x^4) * (3*(4 - 4*u*x^2 - x))) := by
    have hDn := hD.ne'
    have hSn := hS.ne'
    have hxn := hx0.ne'
    have c : u*x*(1/x+u*x) = u*(1+u*x^2) := by field_simp
    rw [c]
    generalize hE : 4 - 4*u*x^2 - x = E at hDn
    field_simp
    rw [← hE]
    ring
  rw [e, key]
  have := numerator hu.le hu1 hx0.le hx2
  positivity

end EmptyRows

import Activity.RingGood
import Activity.RingUpperThree

/-!
# The induction for avoidance up to the threshold

For `1/2 ≤ r` marked labels of mass `σ ≤ 1` in the rows of `A` are avoided with probability at
least `1 - r + del r #A * room + (1 - r) * (r - del r #A) * (1 - σ)`.
-/

open Finset Function FreeLabel NTCoeff
open scoped Classical
namespace Neutral

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-- The bound for one set of rows. -/
def UpGood (L : R → Type*) [∀ r, Fintype (L r)] (r : ℝ) (A : Finset R) : Prop :=
  ∀ (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ), Partial G m →
    ∀ S : Set (Σ r, L r), ∑ i ∈ A, mark S m i ≤ 1 →
      ((1-r) + del r #A * room G m A + (1-r)*(r - del r #A) * (1 - ∑ i ∈ A, mark S m i)) *
        FreeLabel.count G m (vac (r/(1-r)) m) A ≤ FreeLabel.count G (off S m) (vac (r/(1-r)) m) A

omit [Fintype R] in
theorem mark_le_mass (hm : ∀ v, 0 ≤ m v) (S : Set (Σ r, L r)) (i : R) : mark S m i ≤ mass m i := by
  have := mass_off S m i
  have : 0 ≤ mass (off S m) i := sum_nonneg fun a _ => off_nonneg hm S _
  linarith

theorem up_single {r : ℝ} (hr : 0 < r) (h1 : r < 1) (i : R) : UpGood L r {i} := by
  intro G m h S hS
  have hu := mark_le_mass h.nonneg S i
  have hx0 : 0 ≤ mass m i := (mark_nonneg h.nonneg S i).trans hu
  rw [sum_singleton] at hS
  have := one_scalar_up hr h1 hx0 (h.rows i) hS hu
  simp only [count_single, card_singleton, sum_singleton, room, spare, prod_singleton, lk_self,
    zero_div, sub_zero, mass_off, vac_eq hr h1]
  convert this using 1 <;> ring

/-- Deleting one row, from the bound for the remaining rows. -/
theorem up_low {r : ℝ} (hr : 0 < r) (h1 : r < 1) {A : Finset R} {i : R} (hi : i ∈ A)
    (ih : UpGood L r (A.erase i)) (h : Partial G m) :
    (1/r - r + del r #(A.erase i) * (mass m i * room G m (A.erase i)) +
      (1-r)*(r - del r #(A.erase i)) * (mass m i - ∑ k ∈ A.erase i, lk G m i k)) *
        FreeLabel.count G m (vac (r/(1-r)) m) (A.erase i) ≤
      FreeLabel.count G m (vac (r/(1-r)) m) A := by
  rw [count_row hi, vac_eq hr h1]
  have := sum_le_sum fun a (_ : a ∈ univ) => mul_le_mul_of_nonneg_left
    (ih G m h (nbr G ⟨i, a⟩) (load_part_le h _ _)) (h.nonneg ⟨i, a⟩)
  refine le_trans (le_of_eq ?_) (add_le_add_right this _)
  set K := FreeLabel.count G m (vac (r/(1-r)) m) (A.erase i)
  set d := del r #(A.erase i)
  have e : ∑ a, m ⟨i, a⟩ * (((1-r) + d * room G m (A.erase i) + (1-r)*(r-d) *
      (1 - ∑ k ∈ A.erase i, mark (nbr G ⟨i, a⟩) m k)) * K) =
      (((1-r) + d * room G m (A.erase i) + (1-r)*(r-d)) * mass m i -
        (1-r)*(r-d) * ∑ k ∈ A.erase i, lk G m i k) * K := by
    rw [← sum_load, mass, mul_sum, mul_sum, ← sum_sub_distrib, sum_mul]
    exact sum_congr rfl fun a _ => by ring
  rw [e]
  ring

theorem free_nonneg (h : Partial G m) (A : Finset R) (i : R) :
    0 ≤ mass m i - ∑ k ∈ A, lk G m i k := by
  rw [← sum_load, mass, ← sum_sub_distrib]
  exact sum_nonneg fun a _ => by nlinarith [h.nonneg ⟨i, a⟩, load_part_le h A ⟨i, a⟩]

/-- The spare capacity after deleting the marks and one row. -/
theorem spare_step (h : Partial G m) (S : Set (Σ r, L r)) {A : Finset R} {i : R} (hi : i ∈ A)
    (hS : ∑ k ∈ A, mark S m k ≤ 1) :
    spare G m A ≤ spare (strip G S) (off S m) (A.erase i) +
      (mass (off S m) i - ∑ k ∈ A.erase i, lk (strip G S) (off S m) i k) := by
  have hmass (k : R) : mass (off S m) k = mass m k - mark S m k := mass_off S m k
  have hσ : ∑ k ∈ A, mark S m k = ∑ k ∈ A.erase i, mark S m k + mark S m i :=
    (sum_erase_add A _ hi).symm
  have e1 : ∑ j ∈ A, ∑ k ∈ A, lk (strip G S) (off S m) j k ≤ ∑ j ∈ A, ∑ k ∈ A, lk G m j k :=
    sum_le_sum fun j _ => sum_le_sum fun k _ => lk_strip_le h.nonneg S j k
  rw [links_erase hi] at e1
  have e2 : ∑ k ∈ A, (mass m k - 1) =
      ∑ k ∈ A.erase i, (mass (off S m) k - 1) + ∑ k ∈ A.erase i, mark S m k + (mass m i - 1) := by
    rw [← sum_erase_add A _ hi, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun k _ => by rw [hmass]; ring
  unfold spare
  rw [e2]
  linarith [hmass i]

theorem clip_step {j q l : ℝ} (hl : 0 ≤ l) (hj : j ≤ q + l) :
    min 1 (max j 0) ≤ min 1 (max q 0) + l := by
  have h1 : max j 0 ≤ max q 0 + l :=
    max_le (hj.trans (by linarith [le_max_left q 0])) (add_nonneg (le_max_right _ _) hl)
  rcases le_total 1 (max q 0) with h' | h'
  · rw [min_eq_left h']; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h']; exact (min_le_right _ _).trans h1

/-- Deleting a row of a system with at least three rows. The loss is a difference of products. -/
theorem up_drop {r : ℝ} (hr : 0 < r) (h1 : r < 1) {A : Finset R} {i : R} (hi : i ∈ A)
    (hη : 2 * del r #(A.erase i) ≤ (1-r)*(r - del r #(A.erase i)))
    (ih : UpGood L r (A.erase i)) (h : Partial G m) (S : Set (Σ r, L r))
    (hS : ∑ k ∈ A, mark S m k ≤ 1) :
    (1/r - r + del r #(A.erase i) * room G m A) *
        FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) (A.erase i) -
      FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) A ≤
    del r #(A.erase i) * (min 1 (max (spare G m A) 0) *
      (max (mass m i - 1) 0 * ∏ k ∈ A.erase i, max (mass m k - 1) 0 -
        (mass m i - mark S m i) * ∏ k ∈ A.erase i, max (mass m k - 1 - mark S m k) 0)) *
      FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) (A.erase i) := by
  have h0 := h.strip S
  have hs : 0 < r/(1-r) := div_pos hr (by linarith)
  have hstep := spare_step h S hi hS
  have low := up_low hr h1 hi ih h0
  have hℓ := free_nonneg h0 (A.erase i) i
  have hx2 := h0.rows i
  have hmass (k : R) : mass (off S m) k = mass m k - mark S m k := mass_off S m k
  have hx0 : 0 ≤ mass (off S m) i := sum_nonneg fun a _ => h0.nonneg _
  have hK : 0 < FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) (A.erase i) :=
    count_pos h0.nonneg (vac_pos hs h0.rows) _
  have hd : 0 < del r #(A.erase i) := del_pos hr _
  set G' := strip G S
  set m0 := off S m
  set K := FreeLabel.count G' m0 (vac (r/(1-r)) m0) (A.erase i)
  set d := del r #(A.erase i)
  set ℓ := mass m0 i - ∑ k ∈ A.erase i, lk G' m0 i k
  obtain ⟨-, p2, p3, -, -⟩ := prod_shift (A.erase i) (f := fun k => mass m k - 1)
    (u := mark S m) (fun k => by linarith [h.rows k]) (mark_nonneg h.nonneg S)
  set Q := ∏ k ∈ A.erase i, max (mass m k - 1 - mark S m k) 0 with hQ
  have e : room G' m0 (A.erase i) = min 1 (max (spare G' m0 (A.erase i)) 0) * Q := by
    unfold room
    congr 1
    exact prod_congr rfl fun k _ => by rw [hmass]; congr 1; ring
  have e' : room G m A = min 1 (max (spare G m A) 0) * (max (mass m i - 1) 0 *
      ∏ k ∈ A.erase i, max (mass m k - 1) 0) := by
    unfold room; rw [mul_prod_erase A (fun k => max (mass m k - 1) 0) hi]
  have c := clip_step hℓ hstep
  have hxQ : 0 ≤ mass m0 i * Q := mul_nonneg hx0 p2
  have c1 := mul_le_mul_of_nonneg_right c hxQ
  have c2 : ℓ * (mass m0 i * Q) ≤ ℓ * 2 :=
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hx0 p3).trans hx2) hℓ
  have c3 : room G m A - mass m0 i * room G' m0 (A.erase i) - 2*ℓ ≤
      min 1 (max (spare G m A) 0) * (max (mass m i - 1) 0 *
        ∏ k ∈ A.erase i, max (mass m k - 1) 0 - (mass m i - mark S m i) * Q) := by
    rw [e', e, ← hmass i]
    linarith
  have c4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c3 hd.le) hK.le
  have c5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη hℓ) hK.le
  linarith

/-- The loss for any number of rows. -/
theorem drop_many {i : R} {B : Finset R} (h : Partial G m) (S : Set (Σ r, L r))
    (hu1 : mark S m i ≤ 1) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g * (max (mass m i - 1) 0 * ∏ k ∈ B, max (mass m k - 1) 0 -
        (mass m i - mark S m i) * ∏ k ∈ B, max (mass m k - 1 - mark S m k) 0) ≤
      ∑ k ∈ B, mark S m k := by
  have hu0 := mark_nonneg h.nonneg S
  obtain ⟨p1, p2, -, -, -⟩ := prod_shift B (f := fun k => mass m k - 1)
    (u := mark S m) (fun k => by linarith [h.rows k]) hu0
  set P := ∏ k ∈ B, max (mass m k - 1) 0
  set Q := ∏ k ∈ B, max (mass m k - 1 - mark S m k) 0
  have hV : 0 ≤ ∑ k ∈ B, mark S m k := sum_nonneg fun k _ => hu0 k
  have hx := sub_nonneg.mpr (mark_le_mass h.nonneg S i)
  have hb0 : 0 ≤ max (mass m i - 1) 0 := le_max_right _ _
  have hb1 : max (mass m i - 1) 0 ≤ 1 := max_le (by linarith [h.rows i]) zero_le_one
  have hbx : max (mass m i - 1) 0 ≤ mass m i - mark S m i := max_le (by linarith) hx
  refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ ∑ k ∈ B, mark S m k) hg0).trans
    (mul_le_of_le_one_left hV hg1)
  have a1 := mul_le_mul_of_nonneg_right hbx p2
  have a2 := (mul_le_mul_of_nonneg_left (show P - Q ≤ _ by linarith) hb0).trans
    (mul_le_of_le_one_left hV hb1)
  linarith

/-! ### Two rows -/

theorem count_pair {i k : R} (hik : i ≠ k) (z : R → ℝ) :
    FreeLabel.count G m z {i, k} = (z i + mass m i) * (z k + mass m k) - lk G m i k := by
  have hki : i ∉ ({k} : Finset R) := by simpa using hik
  rw [count_insert hki]
  simp only [count_single, mass_off]
  have : ∑ a, m ⟨i, a⟩ * (z k + (mass m k - mark (nbr G ⟨i, a⟩) m k)) =
      mass m i * (z k + mass m k) - lk G m i k := by
    rw [lk, show mass m i = ∑ a, m ⟨i, a⟩ from rfl, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [this]
  ring

omit [Fintype R] in
theorem vac_add {r : ℝ} (hr : 0 < r) (h1 : r < 1) (i : R) :
    vac (r/(1-r)) m i + mass m i = 1/r + r*(mass m i - 1) := by rw [vac_eq hr h1]; ring

omit [Fintype R] in
theorem spare_pair {i k : R} (hik : i ≠ k) :
    spare G m {i, k} = (mass m i - 1) + (mass m k - 1) - lk G m i k := by
  simp only [spare, sum_pair hik, lk_self, lk_symm k i]; ring

theorem lk_le (h : Partial G m) (i k : R) : lk G m i k ≤ mass m i := by
  rw [lk, mass]
  exact sum_le_sum fun a _ => mul_le_of_le_one_right (h.nonneg _)
    (by simpa using load_part_le h {k} ⟨i, a⟩)

theorem lk_le_mul (h : Partial G m) (i k : R) : lk G m i k ≤ mass m i * mass m k := by
  rw [lk, mass, sum_mul]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (mark_le_mass h.nonneg _ k) (h.nonneg _)

/-- Deleting one of two rows. -/
theorem up_two {r : ℝ} (hr : 0 < r) (h1 : r < 1) (hq : r^2 ≤ 1/2) {i k : R} (hik : i ≠ k)
    (h : Partial G m) (S : Set (Σ r, L r)) (hS : ∑ k ∈ {i, k}, mark S m k ≤ 1) :
    (1/r - r + del r 1 * room G m {i, k}) *
        FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) {k} ≤
      FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) {i, k} := by
  have h0 := h.strip S
  have hu0 := mark_nonneg h.nonneg S
  have hmass (k : R) : mass (off S m) k = mass m k - mark S m k := mass_off S m k
  have hx0 (k : R) : 0 ≤ mass (off S m) k := sum_nonneg fun a _ => h0.nonneg _
  have hlk := lk_strip_le (G := G) h.nonneg S i k
  rw [sum_pair hik] at hS
  have hP0 : 0 ≤ max (mass m i - 1) 0 * max (mass m k - 1) 0 :=
    mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hk1 : max (mass m k - 1) 0 ≤ 1 := max_le (by linarith [h.rows k]) zero_le_one
  have := two_scalar_up (P := max (mass m i - 1) 0 * max (mass m k - 1) 0)
    (H := room G m {i, k}) (y := mass (off S m) k) hr hq (hx0 i) (h0.rows k) (lk_le h0 i k)
    (lk_le_mul h0 i k) (room_bounds h.rows _).1
    (le_one_of_mul (max_le (by linarith [h.rows i]) zero_le_one) (le_max_right _ _) hk1)
    ((mul_le_of_le_one_right (le_max_right _ _) hk1).trans (max_le (by linarith [hmass i, hu0 k])
      (hx0 i)))
    (by
      rw [room, prod_pair hik, spare_pair hik]
      refine mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (max_le_max ?_ le_rfl)) hP0
      linarith [hmass i, hmass k])
  rw [count_pair hik, count_single, vac_add hr h1, vac_add hr h1]
  convert this using 2 <;> ring

/-- Deletion without a correction. -/
theorem up_delete {r : ℝ} (hr : 1/2 ≤ r) (hr1 : r ≤ 1139/2000) {A : Finset R} {i : R}
    (hi : i ∈ A) (hc : 1 ≤ #(A.erase i)) (ih : UpGood L r (A.erase i)) (h : Partial G m) :
    (1/r - r) * FreeLabel.count G m (vac (r/(1-r)) m) (A.erase i) ≤
      FreeLabel.count G m (vac (r/(1-r)) m) A := by
  have h0 : 0 < r := by linarith
  have h1 : r < 1 := by linarith
  refine le_trans ?_ (up_low h0 h1 hi ih h)
  have hK := count_pos (G := G) h.nonneg (vac_pos (div_pos h0 (sub_pos.mpr h1)) h.rows)
    (A.erase i)
  have hd := del_pos h0 #(A.erase i)
  have hx : 0 ≤ mass m i := sum_nonneg fun a _ => h.nonneg _
  have a1 := mul_nonneg hd.le (mul_nonneg hx (room_bounds (G := G) h.rows (A.erase i)).1)
  have a2 := mul_nonneg (hd.le.trans ((gain_del hr hr1).1 _ hc)) (free_nonneg h (A.erase i) i)
  exact mul_le_mul_of_nonneg_right (by linarith) hK.le

/-- **Two rows of mass at least one.** The bound for marks with its full correction. -/
theorem pair_gain {r : ℝ} (hr : 1/2 ≤ r) (hr1 : r ≤ 1139/2000) {k l : R} (hkl : k ≠ l)
    (ih : UpGood L r {k, l}) (h : Partial G m) (hk : 1 ≤ mass m k) (hl : 1 ≤ mass m l)
    (S : Set (Σ r, L r)) (hS : ∑ j ∈ {k, l}, mark S m j ≤ 1) :
    (1-r) * FreeLabel.count G m (vac (r/(1-r)) m) {k, l} +
      r^3*((mass m k - 1)*(mass m l - 1)) * (min 1 (max (spare G m {k, l}) 0) +
        2*(1 - ∑ j ∈ {k, l}, mark S m j)) + r*max (spare G m {k, l} - 1) 0 ≤
      FreeLabel.count G (off S m) (vac (r/(1-r)) m) {k, l} := by
  have h0 : 0 < r := by linarith
  have h1 : r < 1 := by linarith
  obtain ⟨q0, q1, -⟩ := upper_sq hr hr1
  have hk2 := h.rows k
  have hl2 := h.rows l
  have hαβ0 : 0 ≤ (mass m k - 1)*(mass m l - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hαβ1 : (mass m k - 1)*(mass m l - 1) ≤ 1 :=
    (mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith)
  have hK : FreeLabel.count G m (vac (r/(1-r)) m) {k, l} =
      (1/r + r*(mass m k - 1))*(1/r + r*(mass m l - 1)) - lk G m k l := by
    rw [count_pair hkl, vac_add h0 h1, vac_add h0 h1]
  rcases le_or_gt (spare G m {k, l}) 0 with hj | hj
  · -- no spare capacity: the induction hypothesis is enough
    have hi := ih G m h S hS
    rw [card_pair hkl] at hi
    rw [max_eq_right hj, min_eq_right zero_le_one, max_eq_right (by linarith), mul_zero, add_zero,
      zero_add]
    set w := 1 - ∑ j ∈ {k, l}, mark S m j with hw
    have w0 : 0 ≤ w := sub_nonneg.mpr hS
    set K := FreeLabel.count G m (vac (r/(1-r)) m) {k, l}
    have hK2 : 2 ≤ K := by
      have e1 : (1/r)^2 = 1/r^2 := by field_simp
      have e2 : 3 ≤ 1/r^2 := by rw [le_div_iff₀ (by positivity)]; linarith
      have hrr : 1/r*r = 1 := by field_simp
      have := lk_le h k l
      have := mul_nonneg (sq_nonneg r) hαβ0
      rw [hK]
      linear_combination e2 + ‹lk G m k l ≤ mass m k› + hl + this - e1 -
        (mass m k - 1 + mass m l - 1) * hrr
    have hd := del_pos h0 2
    have hd2 := (upper_del hr hr1).2.1
    have a1 : 0 ≤ del r 2 * room G m {k, l} * K :=
      mul_nonneg (mul_nonneg hd.le (room_bounds h.rows _).1) (by linarith)
    have a2 : (861/2000)*(458/1000) ≤ (1-r)*(r-del r 2) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have a3 : 2*r^3 ≤ (1-r)*(r-del r 2)*K := by
      have b1 : 2*r^3 ≤ 37/100 := by nlinarith
      have := mul_le_mul a2 hK2 (by norm_num) (le_trans (by norm_num) a2)
      linarith
    have a4 := mul_le_mul_of_nonneg_right a3 w0
    have a5 := mul_le_mul_of_nonneg_left hαβ1 (mul_nonneg (pow_pos h0 3).le w0)
    linarith
  · have h0' := h.strip S
    have hmass (k : R) : mass (off S m) k = mass m k - mark S m k := mass_off S m k
    have hlk := lk_strip_le (G := G) h.nonneg S k l
    have hu0 := mark_nonneg h.nonneg S
    rw [sum_pair hkl] at hS ⊢
    have b1 := lk_le h0' k l
    have b2 := lk_le h0' l k
    rw [lk_symm, hmass] at b2
    rw [hmass] at b1
    have hsp := spare_pair (G := G) (m := m) hkl
    set e := lk (strip G S) (off S m) k l
    have hg := gain_two (e := e) hr hr1 (sub_nonneg.mpr hk) (sub_nonneg.mpr hl)
      (by linarith) (by linarith) (hu0 k) (hu0 l) hS (by linarith) (by linarith) (by linarith)
    have hoff : FreeLabel.count G (off S m) (vac (r/(1-r)) m) {k, l} =
        (1/r + r*(mass m k - 1) - mark S m k)*(1/r + r*(mass m l - 1) - mark S m l) - e := by
      rw [← count_strip_off, count_pair hkl, hmass, hmass, ← add_sub_assoc, ← add_sub_assoc,
        vac_add h0 h1, vac_add h0 h1]
    rw [hK, hoff]
    refine le_trans ?_ hg
    have hje : spare G m {k, l} ≤ mass m k - 1 + (mass m l - 1) - e := by linarith
    have c1 : (1-r)*((1/r + r*(mass m k - 1))*(1/r + r*(mass m l - 1)) - lk G m k l) ≤
        (1-r)*((1/r + r*(mass m k - 1))*(1/r + r*(mass m l - 1)) - e) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have c2 : min 1 (max (spare G m {k, l}) 0) ≤ min 1 (mass m k - 1 + (mass m l - 1) - e) :=
      min_le_min le_rfl (max_le hje (by linarith))
    have c3 := mul_le_mul_of_nonneg_left c2 (mul_nonneg (pow_pos h0 3).le hαβ0)
    have c4 : r*max (spare G m {k, l} - 1) 0 ≤ r*max (mass m k - 1 + (mass m l - 1) - e - 1) 0 :=
      mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) h0.le
    linarith

/-! ### Three rows -/

/-- Deleting one of three rows. -/
theorem up_row_three {r : ℝ} (hr : 1/2 ≤ r) (hr1 : r ≤ 1139/2000) {A : Finset R} {i k l : R}
    (hi : i ∈ A) (hkl : k ≠ l) (hA : A.erase i = {k, l}) (ih : UpGood L r (A.erase i))
    (h : Partial G m) (S : Set (Σ r, L r)) (hS : ∑ k ∈ A, mark S m k ≤ 1) {P : ℝ} (hP0 : 0 ≤ P)
    (hPx : P ≤ mass (off S m) i) :
    del r 2 * (min 1 (max (spare G m A) 0) * P) *
        FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) (A.erase i) -
      (FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) A - (1/r-r) *
        FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) (A.erase i)) ≤
      r^3*(min 1 (max (spare G m A) 0) * (P*(1 - r^4/(1+r^2+r^4) + r^4/(1+r^2+r^4) *
        ((mass (off S m) k - 1)*(mass (off S m) l - 1))) -
        mass (off S m) i*(max (mass (off S m) k - 1) 0 * max (mass (off S m) l - 1) 0))) := by
  have h0 : 0 < r := by linarith
  have h1 : r < 1 := by linarith
  have h0' := h.strip S
  have hstep := spare_step h S hi hS
  have hfree := free_nonneg h0' (A.erase i) i
  have hdel := up_delete hr hr1 hi (by rw [hA, card_pair hkl]; norm_num) ih h0'
  have hrow := count_row (G := strip G S) (m := off S m) (z := vac (r/(1-r)) (off S m)) hi
  have hsum := sum_load (G := strip G S) (m := off S m) (A.erase i) i
  rw [hA] at *
  set G' := strip G S
  set m0 := off S m
  have hsp := spare_pair (G := G') (m := m0) hkl
  have hlk0 := lk_nonneg (G := G') h0'.nonneg k l
  refine row_three_scalar (q := spare G' m0 {k, l}) h0 h1.le ?_ (by linarith)
    (by linarith [h0'.rows k]) (by linarith [h0'.rows l]) (sum_nonneg fun a _ => h0'.nonneg _)
    (h0'.rows i) hfree hP0 hPx rfl hstep hdel ?_
  · rw [count_pair hkl, vac_add h0 h1, vac_add h0 h1, hsp]
    field_simp
    ring
  · intro hα hβ
    rw [hrow, vac_eq h0 h1]
    have := sum_le_sum fun a (_ : a ∈ univ) => mul_le_mul_of_nonneg_left
      (pair_gain hr hr1 hkl ih h0' (by linarith) (by linarith) (nbr G' ⟨i, a⟩)
        (load_part_le h0' {k, l} ⟨i, a⟩)) (h0'.nonneg ⟨i, a⟩)
    refine le_trans (le_of_eq ?_) (add_le_add_right this _)
    set K := FreeLabel.count G' m0 (vac (r/(1-r)) m0) {k, l}
    set M := min 1 (max (spare G' m0 {k, l}) 0)
    set N := max (spare G' m0 {k, l} - 1) 0
    set c := r^3*((mass m0 k - 1)*(mass m0 l - 1))
    have e : ∑ a, m0 ⟨i, a⟩ * ((1-r)*K + c*(M + 2*(1 - ∑ j ∈ {k, l}, mark (nbr G' ⟨i, a⟩) m0 j)) +
        r*N) = ((1-r)*K + c*(M+2) + r*N) * mass m0 i - 2*c*∑ j ∈ {k, l}, lk G' m0 i j := by
      rw [← hsum, mass, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [e]
    ring

theorem poly_three {ι : Type*} [DecidableEq ι] {i k l : ι} (hik : i ≠ k) (hil : i ≠ l)
    (hkl : k ≠ l) (u : ι → ℝ) (W : Finset ι → ℝ) (t : ℝ) :
    poly {i, k, l} u W t = W ∅ + t*(u i * W {i} + u k * W {k} + u l * W {l}) +
      t^2*(u k * u l * W {k, l} + u i * u l * W {i, l} + u i * u k * W {i, k}) +
      t^3*(u i * u k * u l * W {i, k, l}) := by
  have h1 : i ∉ ({k, l} : Finset ι) := by simp [hik, hil]
  have h2 : k ∉ ({l} : Finset ι) := by simpa using hkl
  have h3 : ({l} : Finset ι) = insert l ∅ := rfl
  have h4 : i ∉ ({k} : Finset ι) := by simpa using hik
  have h5 : i ∉ ({l} : Finset ι) := by simpa using hil
  unfold poly
  rw [sum_powerset_insert h1, sum_powerset_insert h2, sum_powerset_insert h2, h3,
    sum_powerset_insert (notMem_empty l), sum_powerset_insert (notMem_empty l),
    sum_powerset_insert (notMem_empty l), sum_powerset_insert (notMem_empty l)]
  simp only [powerset_empty, sum_singleton, insert_empty_eq, prod_empty, prod_singleton,
    prod_insert h1, prod_insert h2, prod_insert h4, prod_insert h5]
  ring

/-- Three rows, from the three deletion estimates. -/
theorem three_poly {ι : Type*} [DecidableEq ι] {i k l : ι} (hik : i ≠ k) (hil : i ≠ l)
    (hkl : k ≠ l) {u b : ι → ℝ} {W : Finset ι → ℝ} {r g d : ℝ} (hr : 1/2 ≤ r)
    (hr1 : r ≤ 1139/2000) (hd0 : 0 ≤ d) (hd : d ≤ 133/10000)
    (hrel : d * (1/r + del r 2) = r * del r 2) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hu : ∀ j, 0 ≤ u j) (hs : u i + u k + u l ≤ 1) (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1)
    (hW : ∀ B, 0 ≤ W B) (W1 : W {k, l} = 1/r+r*(b i - u i)) (W2 : W {i, l} = 1/r+r*(b k - u k))
    (W3 : W {i, k} = 1/r+r*(b l - u l)) (W4 : W {i, k, l} = 1)
    (D1 : del r 2*(g*(b i * b k * b l))*W {i} - (W ∅ - (1/r-r)*W {i}) ≤
      r^3*(g*(b i * b k * b l*(1 - r^4/(1+r^2+r^4) + r^4/(1+r^2+r^4)*((b k - u k)*(b l - u l))) -
        (1+b i-u i)*(max (b k - u k) 0 * max (b l - u l) 0))))
    (D2 : del r 2*(g*(b i * b k * b l))*W {k} - (W ∅ - (1/r-r)*W {k}) ≤
      r^3*(g*(b i * b k * b l*(1 - r^4/(1+r^2+r^4) + r^4/(1+r^2+r^4)*((b i - u i)*(b l - u l))) -
        (1+b k-u k)*(max (b i - u i) 0 * max (b l - u l) 0))))
    (D3 : del r 2*(g*(b i * b k * b l))*W {l} - (W ∅ - (1/r-r)*W {l}) ≤
      r^3*(g*(b i * b k * b l*(1 - r^4/(1+r^2+r^4) + r^4/(1+r^2+r^4)*((b i - u i)*(b k - u k))) -
        (1+b l-u l)*(max (b i - u i) 0 * max (b k - u k) 0)))) :
    ((1-r) + d*(g*(b i * b k * b l))) * poly {i, k, l} u W r - poly {i, k, l} u W (-(1-r)) ≤
      -(1-((1-r) + d*(g*(b i * b k * b l)))) * (1 - ∑ j ∈ {i, k, l}, u j) *
        coeff {i, k, l} u W 0 := by
  have h0 : 0 < r := by linarith
  have hsum : ∑ j ∈ {i, k, l}, u j = u i + u k + u l := by
    rw [sum_insert (by simp [hik, hil]), sum_pair hkl, add_assoc]
  have hc0 : coeff {i, k, l} u W 0 = W ∅ := by simp [coeff]
  have P0 : 0 ≤ b i * b k * b l := mul_nonneg (mul_nonneg (hb0 i) (hb0 k)) (hb0 l)
  have P1 : b i * b k * b l ≤ 1 :=
    (mul_le_of_le_one_left (hb0 l) ((mul_le_of_le_one_left (hb0 k) (hb1 i)).trans (hb1 k))).trans
      (hb1 l)
  have hfin := three_final (A0 := (1-r) + d*(g*(b i * b k * b l))) hr hr1 hd0 hd hg0 hg1 (hu i)
    (hu k) (hu l) hs (hb0 i) (hb0 k) (hb0 l) (hb1 i) (hb1 k) (hb1 l) rfl
  rw [hsum, hc0, poly_three hik hil hkl, poly_three hik hil hkl, W1, W2, W3, W4]
  set P := b i * b k * b l with hP
  set H := g*P with hH
  have H0 : 0 ≤ H := mul_nonneg hg0 P0
  have H1 : H ≤ 1 := (mul_le_of_le_one_left P0 hg1).trans P1
  have dH : d*H ≤ d := mul_le_of_le_one_right hd0 H1
  have dH0 : 0 ≤ d*H := mul_nonneg hd0 H0
  set A0 := (1-r) + d*H with hA0
  have hA2 : 0 ≤ 1 - A0 := by linarith
  have a1 : A0*r + (1-r) ≤ (1-A0) * (1/r - r + del r 2*H) := by
    have : (1-A0) * (1/r - r + del r 2*H) - (A0*r + (1-r)) = d*del r 2*(H*(1-H)) := by
      have hrr : r * (1/r) = 1 := by field_simp
      simp only [hA0]
      linear_combination (-H)*hrel + hrr
    have := mul_nonneg (mul_nonneg hd0 (del_pos h0 2).le) (mul_nonneg H0 (sub_nonneg.mpr H1))
    linarith
  set c1 := u i * W {i} + u k * W {k} + u l * W {l} with hc1
  have c10 : 0 ≤ c1 := by
    have := mul_nonneg (hu i) (hW {i})
    have := mul_nonneg (hu k) (hW {k})
    have := mul_nonneg (hu l) (hW {l})
    linarith
  have a2 := mul_le_mul_of_nonneg_right a1 c10
  have a3 : (1/r - r + del r 2*H)*c1 - (u i + u k + u l)*W ∅ ≤
      r^3*(g*Y3 (r^4/(1+r^2+r^4)) (b i) (b k) (b l) (u i) (u k) (u l)) := by
    have t1 := mul_le_mul_of_nonneg_left D1 (hu i)
    have t2 := mul_le_mul_of_nonneg_left D2 (hu k)
    have t3 := mul_le_mul_of_nonneg_left D3 (hu l)
    simp only [hc1]
    unfold Y3
    rw [← hP]
    linarith
  have a4 := mul_le_mul_of_nonneg_left a3 hA2
  linarith

/-! ### Four rows -/

/-- The share of `k` in the loss of `i`. -/
noncomputable def share (A : Finset R) (b a : R → ℝ) (i k : R) : ℝ :=
  max (b i * ((∏ j ∈ (A.erase i).erase k, b j + ∏ j ∈ (A.erase i).erase k, a j +
    ∏ j ∈ (A.erase i).erase k, (b j + a j))/6) - a k * ∏ j ∈ (A.erase i).erase k, a j) 0

omit [Fintype R] in
theorem share_add {A : Finset R} (hA : #A = 4) {b a u : R → ℝ} (h0 : ∀ j, 0 ≤ a j)
    (h1 : ∀ j, a j ≤ b j) (h2 : ∀ j, b j ≤ 1) (h3 : ∀ j, b j ≤ a j + u j)
    (hs : ∑ j ∈ A, u j ≤ 1) {i k : R} (hi : i ∈ A) (hk : k ∈ A.erase i) :
    share A b a i k + share A b a k i ≤ 1 := by
  obtain ⟨l, p, hlp, hB⟩ := card_eq_two.mp (show #((A.erase i).erase k) = 2 by
    rw [card_erase_of_mem hk, card_erase_of_mem hi, hA])
  have hB' : (A.erase k).erase i = {l, p} := by rw [erase_right_comm, hB]
  rw [← add_sum_erase A _ hi, ← add_sum_erase _ _ hk, hB, sum_pair hlp] at hs
  unfold share
  rw [hB, hB', prod_pair hlp, prod_pair hlp, prod_pair hlp]
  exact shares (h0 i) (h0 k) (h0 l) (h0 p) (h1 i) (h1 k) (h1 l) (h1 p) (h2 i) (h2 k) (h2 l)
    (h2 p) (h3 i) (h3 k) (h3 l) (h3 p) (by linarith) rfl

omit [Fintype R] in
/-- The difference of two products of three factors, symmetrically. -/
theorem prod_three {B : Finset R} (hB : #B = 3) (b a : R → ℝ) :
    ∏ j ∈ B, b j - ∏ j ∈ B, a j = ∑ k ∈ B, (b k - a k) * ((∏ j ∈ B.erase k, b j +
      ∏ j ∈ B.erase k, a j + ∏ j ∈ B.erase k, (b j + a j))/6) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hB
  have e1 : ({x, y, z} : Finset R).erase x = {y, z} := by grind
  have e2 : ({x, y, z} : Finset R).erase y = {x, z} := by grind
  have e3 : ({x, y, z} : Finset R).erase z = {x, y} := by grind
  have hx : x ∉ ({y, z} : Finset R) := by simp [hxy, hxz]
  simp only [sum_insert hx, prod_insert hx, sum_pair hyz, e1, e2, e3, prod_pair hyz, prod_pair hxz,
    prod_pair hxy]
  ring

/-- The loss for four rows, distributed over the other rows. -/
theorem drop_four {A : Finset R} (hA : #A = 4) {i : R} (hi : i ∈ A) (h : Partial G m)
    (S : Set (Σ r, L r)) (hS : ∑ k ∈ A, mark S m k ≤ 1) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    g * (max (mass m i - 1) 0 * ∏ k ∈ A.erase i, max (mass m k - 1) 0 -
        (mass m i - mark S m i) * ∏ k ∈ A.erase i, max (mass m k - 1 - mark S m k) 0) ≤
      ∑ k ∈ A.erase i, mark S m k * share A (fun k => max (mass m k - 1) 0)
        (fun k => max (mass m k - 1 - mark S m k) 0) i k := by
  have hu0 := mark_nonneg h.nonneg S
  set b : R → ℝ := fun k => max (mass m k - 1) 0 with hb
  set a : R → ℝ := fun k => max (mass m k - 1 - mark S m k) 0 with ha
  have a0 (k : R) : 0 ≤ a k := le_max_right _ _
  have b0 (k : R) : 0 ≤ b k := le_max_right _ _
  have ba (k : R) : b k - a k ≤ mark S m k := by
    have : b k ≤ a k + mark S m k := max_le
      (by linarith [le_max_left (mass m k - 1 - mark S m k) 0]) (add_nonneg (a0 k) (hu0 k))
    linarith
  have hsh (k : R) : 0 ≤ share A b a i k := le_max_right _ _
  have hR : 0 ≤ ∑ k ∈ A.erase i, mark S m k * share A b a i k :=
    sum_nonneg fun k _ => mul_nonneg (hu0 k) (hsh k)
  have hQ : 0 ≤ ∏ k ∈ A.erase i, a k := prod_nonneg fun k _ => a0 k
  refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ ∑ k ∈ A.erase i, mark S m k * share A b a i k)
    hg0).trans (mul_le_of_le_one_left hR hg1)
  change b i * ∏ k ∈ A.erase i, b k - (mass m i - mark S m i) * ∏ k ∈ A.erase i, a k ≤ _
  rcases le_total (mass m i - 1) 0 with h' | h'
  · have : b i = 0 := max_eq_right h'
    rw [this, zero_mul, zero_sub]
    have := mul_nonneg (sub_nonneg.mpr (mark_le_mass h.nonneg S i)) hQ
    linarith
  · have hbi : b i = mass m i - 1 := max_eq_left h'
    have hV := add_sum_erase A (mark S m) hi
    have h3 := prod_three (B := A.erase i) (by rw [card_erase_of_mem hi, hA]) b a
    have h4 : (∑ k ∈ A.erase i, mark S m k) * ∏ k ∈ A.erase i, a k ≤
        (mass m i - mark S m i - b i) * ∏ k ∈ A.erase i, a k :=
      mul_le_mul_of_nonneg_right (by linarith) hQ
    calc b i * ∏ k ∈ A.erase i, b k - (mass m i - mark S m i) * ∏ k ∈ A.erase i, a k
        ≤ b i * (∏ k ∈ A.erase i, b k - ∏ k ∈ A.erase i, a k) -
          (∑ k ∈ A.erase i, mark S m k) * ∏ k ∈ A.erase i, a k := by linarith
      _ = ∑ k ∈ A.erase i, (b i * ((b k - a k) * ((∏ j ∈ (A.erase i).erase k, b j +
          ∏ j ∈ (A.erase i).erase k, a j + ∏ j ∈ (A.erase i).erase k, (b j + a j))/6)) -
          mark S m k * (a k * ∏ j ∈ (A.erase i).erase k, a j)) := by
          rw [h3, mul_sum, sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun k hk => by rw [mul_prod_erase _ a hk]
      _ ≤ _ := by
          refine sum_le_sum fun k _ => ?_
          set X := (∏ j ∈ (A.erase i).erase k, b j + ∏ j ∈ (A.erase i).erase k, a j +
            ∏ j ∈ (A.erase i).erase k, (b j + a j))/6 with hX
          have X0 : 0 ≤ X := by
            have := prod_nonneg fun j (_ : j ∈ (A.erase i).erase k) => b0 j
            have := prod_nonneg fun j (_ : j ∈ (A.erase i).erase k) => a0 j
            have := prod_nonneg fun j (_ : j ∈ (A.erase i).erase k) => add_nonneg (b0 j) (a0 j)
            positivity
          have t1 := mul_le_mul_of_nonneg_right (ba k) (mul_nonneg (b0 i) X0)
          have t2 : mark S m k * (b i * X - a k * ∏ j ∈ (A.erase i).erase k, a j) ≤
              mark S m k * share A b a i k :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (hu0 k)
          linarith

omit [Fintype R] in
theorem pair_symm (A : Finset R) (f : R → R → ℝ) :
    ∑ i ∈ A, ∑ k ∈ A.erase i, f i k = ∑ i ∈ A, ∑ k ∈ A.erase i, f k i :=
  sum_comm' fun x y => by simp only [mem_erase]; tauto

end Neutral

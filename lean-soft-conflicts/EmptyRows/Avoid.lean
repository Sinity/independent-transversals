import EmptyRows.Step
import EmptyRows.Count

/-!
# Avoiding marks

A mark `p` multiplies the mass of every label by `1 - u * p`. If the marked mass is at most `1`, the
sum over all choices keeps at least the part `1 - b` of its value, plus a correction that depends on
the number of rows, on the marked mass and on the spare capacity `room`. Rows may have less mass
than `2`; the missing mass is replaced by empty weight at the rate `1 - b`.
-/

open Finset Function
open scoped Classical
namespace EmptyRows

variable {R : Type*} {L : R → Type*} [Fintype R] [LinearOrder R] [∀ r, Fintype (L r)]
  {κ : (Σ r, L r) → (Σ r, L r) → ℝ} {m : (Σ r, L r) → ℝ} {u l b : ℝ}

/-- The mass of a row. -/
noncomputable def mass (m : (Σ r, L r) → ℝ) (r : R) : ℝ := ∑ a, m ⟨r, a⟩

/-- The marked mass of a row. -/
noncomputable def mk (p m : (Σ r, L r) → ℝ) (r : R) : ℝ := ∑ a, m ⟨r, a⟩ * p ⟨r, a⟩

/-- The empty weight of a row, with the replacement of missing mass. -/
noncomputable def vac (l b : ℝ) (m : (Σ r, L r) → ℝ) (r : R) : ℝ := l - b - (1-b) * mass m r

/-- The unmarked masses. -/
noncomputable def off (p m : (Σ r, L r) → ℝ) (v : Σ r, L r) : ℝ := m v * (1 - p v)

/-- The total cost between two rows. -/
noncomputable def lk (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (m : (Σ r, L r) → ℝ) (i k : R) : ℝ :=
  ∑ a, m ⟨i, a⟩ * mk (κ ⟨i, a⟩) m k

noncomputable def spare (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (m : (Σ r, L r) → ℝ) (A : Finset R) : ℝ :=
  ∑ i ∈ A, (mass m i - 1) - (∑ i ∈ A, ∑ k ∈ A, lk κ m i k) / 2

/-- The spare capacity between `0` and `1`, with a factor for the missing masses. -/
noncomputable def room (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (m : (Σ r, L r) → ℝ) (A : Finset R) : ℝ :=
  min 1 (max (spare κ m A) 0) * ∏ i ∈ A, max (mass m i - 1) 0

/-- Rows of mass at most two, and labels of load at most one. -/
structure Partial (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (m : (Σ r, L r) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ m v
  rows : ∀ r, mass m r ≤ 2
  load : ∀ v, ∑ r, mk (κ v) m r ≤ 1

omit [Fintype R] [LinearOrder R] in
theorem mass_nonneg (hm : ∀ v, 0 ≤ m v) (r : R) : 0 ≤ mass m r := sum_nonneg fun _ _ => hm _

omit [Fintype R] [LinearOrder R] in
theorem mk_nonneg {p : (Σ r, L r) → ℝ} (hp : ∀ v, 0 ≤ p v) (hm : ∀ v, 0 ≤ m v) (r : R) :
    0 ≤ mk p m r := sum_nonneg fun _ _ => mul_nonneg (hm _) (hp _)

omit [Fintype R] [LinearOrder R] in
theorem mk_le_mass {p : (Σ r, L r) → ℝ} (hp : ∀ v, p v ≤ 1) (hm : ∀ v, 0 ≤ m v) (r : R) :
    mk p m r ≤ mass m r := sum_le_sum fun _ _ => mul_le_of_le_one_right (hm _) (hp _)

omit [Fintype R] [LinearOrder R] [∀ r, Fintype (L r)] in
theorem off_nonneg {p : (Σ r, L r) → ℝ} (hp : ∀ v, p v ≤ 1) (hm : ∀ v, 0 ≤ m v) (v) :
    0 ≤ off p m v := mul_nonneg (hm v) (sub_nonneg.mpr (hp v))

omit [Fintype R] [LinearOrder R] [∀ r, Fintype (L r)] in
theorem off_le {p : (Σ r, L r) → ℝ} (hp : ∀ v, 0 ≤ p v) (hm : ∀ v, 0 ≤ m v) (v) :
    off p m v ≤ m v := mul_le_of_le_one_right (hm v) (by linarith [hp v])

omit [Fintype R] [LinearOrder R] in
theorem mass_off (p m : (Σ r, L r) → ℝ) (r : R) : mass (off p m) r = mass m r - mk p m r := by
  rw [mass, mass, mk, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by unfold off; ring

omit [Fintype R] [LinearOrder R] in
theorem mass_hit (u : ℝ) (p m : (Σ r, L r) → ℝ) (r : R) :
    mass (hit u p m) r = mass m r - u * mk p m r := by
  rw [mass, mass, mk, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by unfold hit; ring

omit [Fintype R] [LinearOrder R] in
theorem mk_mono {p m m' : (Σ r, L r) → ℝ} (hp : ∀ v, 0 ≤ p v) (hm : ∀ v, m' v ≤ m v) (r : R) :
    mk p m' r ≤ mk p m r := sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (hm _) (hp _)

omit [LinearOrder R] in
theorem Partial.off (hκ : Cost κ) (h : Partial κ m) {p : (Σ r, L r) → ℝ} (hp : ∀ v, 0 ≤ p v)
    (hp1 : ∀ v, p v ≤ 1) : Partial κ (off p m) where
  nonneg := off_nonneg hp1 h.nonneg
  rows r := by rw [mass_off]; linarith [h.rows r, mk_nonneg hp h.nonneg r]
  load v := (sum_le_sum fun r _ => mk_mono (hκ.nonneg v) (off_le hp h.nonneg) r).trans (h.load v)

omit [Fintype R] [LinearOrder R] in
theorem lk_symm (hκ : Cost κ) (i k : R) : lk κ m i k = lk κ m k i := by
  unfold lk mk
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [hκ.symm]; ring

omit [Fintype R] [LinearOrder R] in
theorem lk_self (hκ : Cost κ) (i : R) : lk κ m i i = 0 :=
  sum_eq_zero fun a _ => by
    rw [mk, sum_eq_zero fun b _ => by rw [hκ.row ⟨i, a⟩ ⟨i, b⟩ rfl, mul_zero], mul_zero]

omit [Fintype R] [LinearOrder R] in
theorem lk_nonneg (hκ : Cost κ) (hm : ∀ v, 0 ≤ m v) (i k : R) : 0 ≤ lk κ m i k :=
  sum_nonneg fun _ _ => mul_nonneg (hm _) (mk_nonneg (hκ.nonneg _) hm _)

omit [Fintype R] [LinearOrder R] in
theorem lk_off_le (hκ : Cost κ) {p : (Σ r, L r) → ℝ} (hp : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1)
    (hm : ∀ v, 0 ≤ m v) (i k : R) : lk κ (off p m) i k ≤ lk κ m i k :=
  sum_le_sum fun _ _ => mul_le_mul (off_le hp hm _) (mk_mono (hκ.nonneg _) (off_le hp hm) k)
    (mk_nonneg (hκ.nonneg _) (off_nonneg hp1 hm) k) (hm _)

omit [LinearOrder R] in
theorem load_part_le (hκ : Cost κ) (h : Partial κ m) (A : Finset R) (v : Σ r, L r) :
    ∑ k ∈ A, mk (κ v) m k ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun k _ _ =>
    mk_nonneg (hκ.nonneg v) h.nonneg k).trans (h.load v)

omit [Fintype R] [LinearOrder R] in
theorem sum_load (A : Finset R) (i : R) :
    ∑ a, m ⟨i, a⟩ * ∑ k ∈ A, mk (κ ⟨i, a⟩) m k = ∑ k ∈ A, lk κ m i k := by
  unfold lk
  rw [sum_comm]
  exact sum_congr rfl fun a _ => mul_sum ..

omit [Fintype R] in
theorem links_erase (hκ : Cost κ) {A : Finset R} {i : R} (hi : i ∈ A) :
    ∑ j ∈ A, ∑ k ∈ A, lk κ m j k =
      ∑ j ∈ A.erase i, ∑ k ∈ A.erase i, lk κ m j k + 2 * ∑ k ∈ A.erase i, lk κ m i k := by
  have e (j : R) : ∑ k ∈ A, lk κ m j k = ∑ k ∈ A.erase i, lk κ m j k + lk κ m j i :=
    (sum_erase_add A _ hi).symm
  rw [← sum_erase_add A _ hi, sum_congr rfl fun j _ => e j, sum_add_distrib, e i, lk_self hκ,
    sum_congr rfl fun j _ => lk_symm (m := m) hκ j i]
  ring

omit [Fintype R] in
theorem room_bounds (hm : ∀ r, mass m r ≤ 2) (A : Finset R) :
    0 ≤ room κ m A ∧ room κ m A ≤ 1 := by
  obtain ⟨-, -, -, h4, h5⟩ := prod_shift A (f := fun i => mass m i - 1) (u := fun _ => 0)
    (fun k => by linarith [hm k]) (fun _ => le_rfl)
  have h1 : 0 ≤ min 1 (max (spare κ m A) 0) := le_min zero_le_one (le_max_right _ _)
  exact ⟨mul_nonneg h1 h4, le_one_of_mul (min_le_left _ _) h4 h5⟩

omit [Fintype R] [LinearOrder R] in
theorem vac_pos (h : Par u l b) (hm : ∀ r, mass m r ≤ 2) (r : R) : 0 < vac l b m r := by
  have := mul_le_mul_of_nonneg_left (hm r) (show 0 ≤ 1-b by linarith [h.b_half])
  unfold vac
  linarith [h.two, h.b_pos]

theorem cnt_single (hκ : Cost κ) (z : R → ℝ) (i : R) : cnt κ u m z {i} = z i + mass m i := by
  rw [cnt_row hκ (mem_singleton_self i)]
  simp [cnt_empty, mass]

theorem cnt_le_erase (h : Par u l b) (hκ : Cost κ) (hm : Partial κ m) {A : Finset R} {k : R}
    (hk : k ∈ A) : cnt κ u m (vac l b m) A ≤ (l+b) * cnt κ u m (vac l b m) (A.erase k) := by
  have hv := vac_pos h hm.rows
  have hK := cnt_pos hκ h.pos.le h.le hm.nonneg hv (A.erase k)
  rw [cnt_row hκ hk]
  calc _ ≤ vac l b m k * cnt κ u m (vac l b m) (A.erase k) +
        ∑ a, m ⟨k, a⟩ * cnt κ u m (vac l b m) (A.erase k) :=
        add_le_add_right (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (sub_nonneg.mp (cnt_loss hκ h.pos.le h.le (fun r => (hv r).le) (fun _ => le_rfl) _ _ _
            (hit_nonneg h.pos.le h.le (hκ.le _) hm.nonneg)
            (hit_le h.pos.le (hκ.nonneg _) hm.nonneg)).1) (hm.nonneg _)) _
    _ = (l - b + b * mass m k) * cnt κ u m (vac l b m) (A.erase k) := by
        rw [← sum_mul, vac, mass]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hK.le
        linarith [mul_le_mul_of_nonneg_left (hm.rows k) h.b_pos.le]

/-- The bound for one set of rows. -/
def Good (κ : (Σ r, L r) → (Σ r, L r) → ℝ) (u l b : ℝ) (A : Finset R) : Prop :=
  ∀ m : (Σ r, L r) → ℝ, Partial κ m → ∀ p : (Σ r, L r) → ℝ, (∀ v, 0 ≤ p v) → (∀ v, p v ≤ 1) →
    ∑ i ∈ A, mk p m i ≤ 1 →
      ((1-b) + del l b #A * room κ m A + 2 * del l b #A * (1 - ∑ i ∈ A, mk p m i)) *
        cnt κ u m (vac l b m) A ≤ cnt κ u (hit u p m) (vac l b m) A

theorem good_single (h : Par u l b) (hκ : Cost κ) (i : R) : Good κ u l b {i} := by
  intro m hm p hp hp1 hS
  have hv := mk_le_mass hp1 hm.nonneg i
  rw [sum_singleton] at hS
  have := one_scalar h (mass_nonneg hm.nonneg i) (hm.rows i) hS hv
  simp only [cnt_single hκ, card_singleton, sum_singleton, room, spare, prod_singleton, lk_self hκ,
    zero_div, sub_zero, mass_hit, vac]
  convert this using 1 <;> ring

/-- Deleting one row, from the bound for the remaining rows. -/
theorem row_low (hκ : Cost κ) {A : Finset R} {i : R} (hi : i ∈ A)
    (ih : Good κ u l b (A.erase i)) (hm : Partial κ m) :
    (l - b + del l b #(A.erase i) * (mass m i * room κ m (A.erase i) +
      2 * (mass m i - ∑ k ∈ A.erase i, lk κ m i k))) * cnt κ u m (vac l b m) (A.erase i) ≤
      cnt κ u m (vac l b m) A := by
  rw [cnt_row hκ hi, vac]
  have := sum_le_sum fun a (_ : a ∈ univ) => mul_le_mul_of_nonneg_left
    (ih m hm (κ ⟨i, a⟩) (hκ.nonneg _) (hκ.le _) (load_part_le hκ hm _ _)) (hm.nonneg ⟨i, a⟩)
  refine le_trans (le_of_eq ?_) (add_le_add_right this _)
  set K := cnt κ u m (vac l b m) (A.erase i)
  set d := del l b #(A.erase i)
  have e : ∑ a, m ⟨i, a⟩ * (((1-b) + d * room κ m (A.erase i) + 2 * d *
      (1 - ∑ k ∈ A.erase i, mk (κ ⟨i, a⟩) m k)) * K) =
      (((1-b) + d * room κ m (A.erase i) + 2 * d) * mass m i -
        2 * d * ∑ k ∈ A.erase i, lk κ m i k) * K := by
    rw [← sum_load, mass, mul_sum, mul_sum, ← sum_sub_distrib, sum_mul]
    exact sum_congr rfl fun a _ => by ring
  rw [e]
  ring

omit [LinearOrder R] in
theorem load_nonneg (hκ : Cost κ) (hm : Partial κ m) (A : Finset R) (i : R) :
    0 ≤ mass m i - ∑ k ∈ A, lk κ m i k := by
  rw [← sum_load, mass, ← sum_sub_distrib]
  exact sum_nonneg fun a _ => by
    nlinarith [hm.nonneg ⟨i, a⟩, load_part_le hκ hm A ⟨i, a⟩]

/-- Deleting a row divides by at least `l - b`. -/
theorem deletion (h : Par u l b) (hκ : Cost κ) {A : Finset R} {i : R} (hi : i ∈ A)
    (ih : (A.erase i).Nonempty → Good κ u l b (A.erase i)) (hm : Partial κ m) :
    cnt κ u m (vac l b m) (A.erase i) ≤ 1/(l-b) * cnt κ u m (vac l b m) A := by
  have hC : 0 < l-b := by linarith [h.two, h.b_half]
  rw [one_div_mul_eq_div, le_div_iff₀ hC, mul_comm]
  rcases (A.erase i).eq_empty_or_nonempty with h0 | h0
  · have : A = {i} := by rw [← insert_erase hi, h0]; rfl
    rw [h0, this, cnt_empty, cnt_single hκ, vac]
    linarith [mul_nonneg h.b_pos.le (mass_nonneg hm.nonneg i)]
  · refine le_trans (mul_le_mul_of_nonneg_right ?_
      (cnt_pos hκ h.pos.le h.le hm.nonneg (vac_pos h hm.rows) _).le) (row_low hκ hi (ih h0) hm)
    have h1 := load_nonneg hκ hm (A.erase i) i
    have h2 := mul_nonneg (mass_nonneg hm.nonneg i) (room_bounds (κ := κ) hm.rows (A.erase i)).1
    have := mul_nonneg (del_pos h #(A.erase i)).le (add_nonneg h2 (mul_nonneg zero_le_two h1))
    linarith

/-- Deleting a row of a system with at least three rows. -/
theorem row_many (h : Par u l b) (hκ : Cost κ) {A : Finset R} {i : R} (hi : i ∈ A)
    (ih : Good κ u l b (A.erase i)) (hm : Partial κ m) {p : (Σ r, L r) → ℝ} (hp : ∀ v, 0 ≤ p v)
    (hp1 : ∀ v, p v ≤ 1) (hS : ∑ k ∈ A, mk p m k ≤ 1) :
    (l - b + del l b #(A.erase i) * room κ m A) *
        cnt κ u (off p m) (vac l b (off p m)) (A.erase i) -
      cnt κ u (off p m) (vac l b (off p m)) A ≤
    del l b #(A.erase i) * (∑ k ∈ A.erase i, mk p m k) *
      cnt κ u (off p m) (vac l b (off p m)) (A.erase i) := by
  have h0 := hm.off hκ hp hp1
  set m0 := off p m
  set K := cnt κ u m0 (vac l b m0) (A.erase i)
  set d := del l b #(A.erase i)
  have hd : 0 < d := del_pos h _
  have hK : 0 < K := cnt_pos hκ h.pos.le h.le h0.nonneg (vac_pos h h0.rows) _
  have hu0 := mk_nonneg hp hm.nonneg
  have hmass (k : R) : mass m0 k = mass m k - mk p m k := mass_off p m k
  have hx0 (k : R) : 0 ≤ mass m0 k := mass_nonneg h0.nonneg k
  have hℓ := load_nonneg hκ h0 (A.erase i) i
  set cr := ∑ k ∈ A.erase i, lk κ m0 i k with hcr
  have low := row_low hκ hi ih h0
  -- the spare capacity
  have hσ : ∑ k ∈ A, mk p m k = ∑ k ∈ A.erase i, mk p m k + mk p m i :=
    (sum_erase_add A _ hi).symm
  have hspare : spare κ m A ≤ spare κ m0 (A.erase i) + (mass m0 i - cr) := by
    have e1 : ∑ j ∈ A, ∑ k ∈ A, lk κ m0 j k ≤ ∑ j ∈ A, ∑ k ∈ A, lk κ m j k :=
      sum_le_sum fun j _ => sum_le_sum fun k _ => lk_off_le hκ hp hp1 hm.nonneg j k
    rw [links_erase hκ hi] at e1
    have e2 : ∑ k ∈ A, (mass m k - 1) =
        ∑ k ∈ A.erase i, (mass m0 k - 1) + ∑ k ∈ A.erase i, mk p m k + (mass m i - 1) := by
      rw [← sum_erase_add A _ hi, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun k _ => by rw [hmass]; ring
    unfold spare
    rw [e2]
    linarith [hmass i]
  have hroom : room κ m A - mass m0 i * room κ m0 (A.erase i) - 2 * (mass m0 i - cr) ≤
      ∑ k ∈ A.erase i, mk p m k := by
    obtain ⟨p1, p2, p3, -, -⟩ := prod_shift (A.erase i) (f := fun k => mass m k - 1)
      (u := mk p m) (fun k => by linarith [hm.rows k]) hu0
    have e : ∏ k ∈ A.erase i, max (mass m0 k - 1) 0 =
        ∏ k ∈ A.erase i, max (mass m k - 1 - mk p m k) 0 :=
      prod_congr rfl fun k _ => by rw [hmass]; congr 1; ring
    unfold room
    rw [e, ← mul_prod_erase A _ hi]
    have hui : mk p m i ≤ 1 := by
      linarith [sum_nonneg fun k (_ : k ∈ A.erase i) => hu0 k]
    refine room_scalar (le_min zero_le_one (le_max_right _ _)) (min_le_left _ _) ?_
      (le_max_right _ _) (max_le (by linarith [hm.rows i]) zero_le_one)
      (max_le (by linarith [hmass i]) (hx0 i)) (h0.rows i) p2 p3 p1 hℓ
      (sum_nonneg fun k _ => hu0 k)
    have : max (spare κ m A) 0 ≤ max (spare κ m0 (A.erase i)) 0 + (mass m0 i - cr) :=
      max_le (hspare.trans (add_le_add_left (le_max_left _ _) _))
        (add_nonneg (le_max_right _ _) hℓ)
    rcases le_total 1 (max (spare κ m0 (A.erase i)) 0) with h' | h'
    · rw [min_eq_left h']
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h']
      exact (min_le_right _ _).trans this
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroom hd.le) hK.le
  linarith

/-- Deleting one of two rows. -/
theorem row_two (h : Par u l b) (hκ : Cost κ) {i k : R} (hik : i ≠ k) (hm : Partial κ m)
    {p : (Σ r, L r) → ℝ} (hp : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1)
    (hS : ∑ k ∈ {i, k}, mk p m k ≤ 1) :
    (l - b + del l b 1 * room κ m {i, k}) * cnt κ u (off p m) (vac l b (off p m)) {k} ≤
      cnt κ u (off p m) (vac l b (off p m)) {i, k} := by
  have h0 := hm.off hκ hp hp1
  set m0 := off p m
  have hu0 := mk_nonneg hp hm.nonneg
  have hmass (k : R) : mass m0 k = mass m k - mk p m k := mass_off p m k
  have hx0 (k : R) : 0 ≤ mass m0 k := mass_nonneg h0.nonneg k
  have hki : i ∉ ({k} : Finset R) := by simpa using hik
  rw [sum_pair hik] at hS
  have hc : cnt κ u m0 (vac l b m0) {i, k} =
      (l - b + b * mass m0 i) * (l - b + b * mass m0 k) - u * lk κ m0 i k := by
    rw [cnt_insert hκ hki]
    simp only [cnt_single hκ, mass_hit, vac]
    have : ∑ a, m0 ⟨i, a⟩ * (l - b - (1-b) * mass m0 k +
        (mass m0 k - u * mk (κ ⟨i, a⟩) m0 k)) =
        mass m0 i * (l - b + b * mass m0 k) - u * lk κ m0 i k := by
      rw [lk, show mass m0 i = ∑ a, m0 ⟨i, a⟩ from rfl, sum_mul, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [this]
    ring
  rw [hc, cnt_single hκ, vac,
    show l - b - (1-b) * mass m0 k + mass m0 k = l - b + b * mass m0 k by ring]
  have hsym : lk κ m i k + lk κ m k i = 2 * lk κ m i k := by rw [lk_symm hκ k i]; ring
  have hlk := lk_off_le hκ hp hp1 hm.nonneg i k
  have hload (a : L i) : mk (κ ⟨i, a⟩) m0 k ≤ 1 := by
    simpa using load_part_le hκ h0 {k} ⟨i, a⟩
  have hP0 : 0 ≤ max (mass m i - 1) 0 * max (mass m k - 1) 0 :=
    mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hk1 : max (mass m k - 1) 0 ≤ 1 := max_le (by linarith [hm.rows k]) zero_le_one
  refine two_scalar (P := max (mass m i - 1) 0 * max (mass m k - 1) 0) h (hx0 i)
    (h0.rows k) ?_ ?_ (room_bounds hm.rows _).1 ?_ ?_ ?_
  · rw [lk, mass]
    exact sum_le_sum fun a _ => mul_le_of_le_one_right (h0.nonneg _) (hload a)
  · rw [lk, mass, sum_mul]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (mk_le_mass (hκ.le _) h0.nonneg k) (h0.nonneg _)
  · exact le_one_of_mul (max_le (by linarith [hm.rows i]) zero_le_one) (le_max_right _ _) hk1
  · refine (mul_le_of_le_one_right (le_max_right _ _) hk1).trans (max_le ?_ (hx0 i))
    linarith [hmass i, hu0 k]
  · rw [room, prod_pair hik]
    refine mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (max_le_max ?_ le_rfl)) hP0
    simp only [spare, sum_pair hik, lk_self hκ]
    linarith [hmass i, hmass k]

/-- **Avoidance of marks**, for every nonempty set of rows. -/
theorem good (h : Par u l b) (hκ : Cost κ) {A : Finset R} (hA : A.Nonempty) : Good κ u l b A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    obtain hcard | hcard : #A = 1 ∨ 2 ≤ #A := by have := hA.card_pos; omega
    · obtain ⟨i, rfl⟩ := card_eq_one.mp hcard
      exact good_single h hκ i
    intro m hm p hp hp1 hS
    set m0 := off p m with hm0
    have h0 : Partial κ m0 := hm.off hκ hp hp1
    set W : Finset R → ℝ := fun B => cnt κ u m0 (vac l b m0) (A \ B) with hW
    set v : R → ℝ := mk p m with hv
    have hv0 : ∀ i, 0 ≤ v i := mk_nonneg hp hm.nonneg
    have hW0 (B : Finset R) : 0 < W B := cnt_pos hκ h.pos.le h.le h0.nonneg (vac_pos h h0.rows) _
    have hmass (k : R) : mass m0 k = mass m k - v k := mass_off p m k
    have e1 : cnt κ u m0 (fun k => vac l b m k + v k) A = poly A v W b := by
      rw [poly, show (fun k => vac l b m k + v k) =
        fun k => vac l b m0 k + b * v k from funext fun k => by
          simp only [vac, hmass]; ring]
      exact cnt_add hκ (vac l b m0) (fun k => b * v k) A m0
    have e0 : cnt κ u m0 (fun k => vac l b m k + (1-u) * v k) A = poly A v W (-(u-b)) := by
      rw [poly, show (fun k => vac l b m k + (1-u) * v k) =
        fun k => vac l b m0 k + -(u-b) * v k from funext fun k => by
          simp only [vac, hmass]; ring]
      exact cnt_add hκ (vac l b m0) (fun k => -(u-b) * v k) A m0
    have hins (B : Finset R) (i : R) : A \ insert i B = (A \ B).erase i := by
      ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    have hWi (i : R) : W {i} = cnt κ u m0 (vac l b m0) (A.erase i) := by
      simp only [hW, sdiff_singleton_eq_erase]
    have hWe : W ∅ = cnt κ u m0 (vac l b m0) A := by simp only [hW, sdiff_empty]
    obtain ⟨n, hn⟩ : ∃ n, #A = n+2 := ⟨#A - 2, by omega⟩
    have hce (i : R) (hi : i ∈ A) : #(A.erase i) = n+1 := by rw [card_erase_of_mem hi, hn]; rfl
    have hanti := del_anti h
    have hc2 : 0 ≤ coeff A v W 2 := coeff_nonneg (fun i _ => hv0 i) (fun B _ => (hW0 B).le) 2
    have hc : 0 < l+b := by linarith [h.two, h.b_pos]
    have main : ∑ i ∈ A, v i * ((l - b + del l b (n+1) * room κ m A) * W {i} - W ∅) ≤
        2 * (l+b) * del l b 2 * coeff A v W 2 := by
      rcases Nat.eq_zero_or_pos n with h' | h'
      · refine (sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hv0 i) ?_).trans
          (by have := (del_pos h 2).le; positivity)
        obtain ⟨k, hk⟩ := card_eq_one.mp ((hce i hi).trans (by omega))
        have hik : i ≠ k := by
          rintro rfl
          exact notMem_erase i A (hk ▸ mem_singleton_self i)
        have hAe : A = {i, k} := by rw [← insert_erase hi, hk]
        rw [hWi, hWe, hk, h']
        have := row_two h hκ hik hm hp hp1 (by rw [← hAe]; exact hS)
        rw [← hAe] at this
        linarith
      · calc _ ≤ ∑ i ∈ A, v i * (del l b 2 * (l+b) *
              ∑ k ∈ A.erase i, v k * W (insert k {i})) := by
              refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hv0 i)
              have hne : (A.erase i).Nonempty := card_pos.mp (by rw [hce i hi]; omega)
              have := row_many h hκ hi (ih _ (by rw [hce i hi]; omega) hne rfl) hm hp hp1 hS
              rw [hce i hi] at this
              rw [hWi, hWe]
              refine this.trans ?_
              have s1 : (∑ k ∈ A.erase i, v k) *
                  cnt κ u m0 (vac l b m0) (A.erase i) ≤
                  (l+b) * ∑ k ∈ A.erase i, v k * W (insert k {i}) := by
                rw [sum_mul, mul_sum]
                refine sum_le_sum fun k hk => ?_
                rw [mul_left_comm]
                refine mul_le_mul_of_nonneg_left ?_ (hv0 k)
                simp only [hW, hins, sdiff_singleton_eq_erase]
                exact cnt_le_erase h hκ h0 hk
              rw [mul_assoc, mul_assoc]
              refine mul_le_mul (hanti (by omega)) s1 (mul_nonneg
                (sum_nonneg fun k _ => hv0 k) ?_) (del_pos h 2).le
              rw [← hWi]; exact (hW0 _).le
          _ = _ := by
              rw [show 2 * (l+b) * del l b 2 * coeff A v W 2 =
                del l b 2 * (l+b) * (2 * coeff A v W 2) by ring, coeff_two, mul_sum]
              exact sum_congr rfl fun i _ => by ring
    have hpoly := ring_poly (s := A) (v := v) (W := W) (d := del l b (n+2)) (d' := del l b (n+1))
      (H := room κ m A) h (fun i _ => hv0 i) hS (fun B _ => (hW0 B).le)
      (fun B hB i hi hiB => by
        simp only [hW, hins]
        have hiA : i ∈ A \ B := mem_sdiff.mpr ⟨hi, hiB⟩
        exact deletion h hκ hiA (fun hne => ih _ ((card_lt_card (erase_ssubset hiA)).trans_le
          (card_le_card sdiff_subset)) hne rfl) h0)
      (room_bounds hm.rows A).1 (room_bounds hm.rows A).2 (del_pos h _).le (del_pos h _).le
      (hanti (by omega)) (del_rel h (n+1)) main
    -- the costs of the marks
    have hfree := free_gain hκ h.pos.le h.le (z := vac l b m) (q := v)
      (fun r => (vac_pos h hm.rows r).le) hv0 (s := 1-u) (by linarith [h.le]) (by linarith [h.pos])
      A m0 (fun v => m v * p v) h0.nonneg (fun v => mul_nonneg (hm.nonneg v) (hp v))
      (fun r => le_rfl)
    rw [show (fun v => m0 v + m v * p v) = m from funext fun v => by simp only [hm0, off]; ring,
      show (fun v => m0 v + (1-u) * (m v * p v)) = hit u p m from
        funext fun v => by simp only [hm0, off, hit]; ring, e1, e0] at hfree
    rw [hn]
    have b1 := mul_nonneg (del_pos h (n+2)).le (room_bounds (κ := κ) hm.rows A).1
    have b2 := mul_nonneg (del_pos h (n+2)).le (sub_nonneg.mpr hS)
    have b3 := mul_le_mul_of_nonneg_right (show 1-u ≤ (1-b) + del l b (n+2) * room κ m A +
      2 * del l b (n+2) * (1 - ∑ i ∈ A, v i) by linarith [h.two_b, h.pos]) hfree.1
    linarith [hfree.2]

end EmptyRows

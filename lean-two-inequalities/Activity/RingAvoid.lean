import Activity.Main
import Activity.RingStep

/-!
# Avoidance with the correction for finite rings

For `0 < r ≤ 1/2` and a nonempty set `A` of rows, marked labels of mass `σ ≤ 1` are avoided with
probability at least `1 - r + del r #A * (room + 2 * (1 - σ))`. Here `room` measures how
far the conflicts in `A` stay below the largest possible mass.
-/

open Finset Function FreeLabel NTCoeff
open scoped Classical
namespace Neutral

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-- The mass of the conflicts between two rows. -/
noncomputable def lk (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (i k : R) : ℝ :=
  ∑ a, m ⟨i, a⟩ * mark (nbr G ⟨i, a⟩) m k

/-- Half of `∑ m v * (1 - load v)` over the labels of `A`, minus half of the missing mass. -/
noncomputable def spare (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (A : Finset R) : ℝ :=
  ∑ i ∈ A, (mass m i - 1) - (∑ i ∈ A, ∑ k ∈ A, lk G m i k) / 2

/-- The spare capacity between `0` and `1`, with a factor for the missing masses. -/
noncomputable def room (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (A : Finset R) : ℝ :=
  min 1 (max (spare G m A) 0) * ∏ i ∈ A, max (mass m i - 1) 0

omit [Fintype R] in
theorem lk_symm (i k : R) : lk G m i k = lk G m k i := by
  unfold lk mark
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  by_cases h : k ≠ i ∧ G.Adj ⟨i, a⟩ ⟨k, b⟩
  · rw [ite_eq_left (show (⟨k, b⟩ : Σ r, L r) ∈ nbr G ⟨i, a⟩ from h),
      ite_eq_left (show (⟨i, a⟩ : Σ r, L r) ∈ nbr G ⟨k, b⟩ from ⟨h.1.symm, h.2.symm⟩)]
    ring
  · rw [ite_eq_right (show (⟨k, b⟩ : Σ r, L r) ∉ nbr G ⟨i, a⟩ from h),
      ite_eq_right (show (⟨i, a⟩ : Σ r, L r) ∉ nbr G ⟨k, b⟩ from
        fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
    ring

omit [Fintype R] in
theorem lk_self (i : R) : lk G m i i = 0 := by
  unfold lk mark
  refine sum_eq_zero fun a _ => ?_
  rw [sum_eq_zero, mul_zero]
  intro b _
  exact ite_eq_right fun h => h.1 rfl

omit [Fintype R] in
theorem lk_nonneg (hm : ∀ v, 0 ≤ m v) (i k : R) : 0 ≤ lk G m i k :=
  sum_nonneg fun _ _ => mul_nonneg (hm _) (mark_nonneg hm _ _)

omit [Fintype R] in
theorem lk_strip_le (hm : ∀ v, 0 ≤ m v) (S : Set (Σ r, L r)) (i k : R) :
    lk (strip G S) (off S m) i k ≤ lk G m i k := by
  refine sum_le_sum fun a _ => mul_le_mul (off_le hm S _) ?_
    (mark_nonneg (off_nonneg hm S) _ _) (hm _)
  refine sum_le_sum fun b _ => ?_
  by_cases h : (⟨k, b⟩ : Σ r, L r) ∈ nbr (strip G S) ⟨i, a⟩
  · have h' : (⟨k, b⟩ : Σ r, L r) ∈ nbr G ⟨i, a⟩ := ⟨h.1, h.2.1⟩
    rw [ite_eq_left h, ite_eq_left h']
    exact off_le hm S _
  · rw [ite_eq_right h]
    split_ifs
    exacts [hm _, le_rfl]

/-- The load of a label in the rows of `A`. -/
theorem load_part_le (h : Partial G m) (A : Finset R) (v : Σ r, L r) :
    ∑ k ∈ A, mark (nbr G v) m k ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun k _ _ =>
    mark_nonneg h.nonneg _ k).trans (by rw [mark_nbr]; exact h.load v)

omit [Fintype R] in
theorem sum_load (A : Finset R) (i : R) :
    ∑ a, m ⟨i, a⟩ * ∑ k ∈ A, mark (nbr G ⟨i, a⟩) m k = ∑ k ∈ A, lk G m i k := by
  unfold lk
  rw [sum_comm]
  exact sum_congr rfl fun a _ => mul_sum ..

omit [Fintype R] in
theorem links_erase {A : Finset R} {i : R} (hi : i ∈ A) :
    ∑ j ∈ A, ∑ k ∈ A, lk G m j k =
      ∑ j ∈ A.erase i, ∑ k ∈ A.erase i, lk G m j k + 2 * ∑ k ∈ A.erase i, lk G m i k := by
  have e (j : R) : ∑ k ∈ A, lk G m j k = ∑ k ∈ A.erase i, lk G m j k + lk G m j i :=
    (sum_erase_add A _ hi).symm
  rw [← sum_erase_add A _ hi, sum_congr rfl fun j _ => e j, sum_add_distrib, e i, lk_self,
    sum_congr rfl fun j _ => lk_symm (G := G) (m := m) j i]
  ring

/-! ### The vacancy weights in terms of `r` -/

omit [Fintype R] in
theorem vac_eq {r : ℝ} (hr : 0 < r) (h1 : r < 1) (m : (Σ r, L r) → ℝ) (i : R) :
    vac (r/(1-r)) m i = 1/r - r - (1-r) * mass m i := by
  have : (1-r) ≠ 0 := by linarith
  have h : 1 + r/(1-r) = 1/(1-r) := by field_simp; ring
  unfold vac
  rw [h]
  field_simp
  ring

theorem rate_eq {r : ℝ} (hr : 0 < r) (h1 : r < 1) : rate (r/(1-r)) = r/(1-r^2) := by
  have : (1-r) ≠ 0 := by linarith
  have : (1+r) ≠ 0 := by linarith
  have h : 1 + r/(1-r) = 1/(1-r) := by field_simp; ring
  have h' : 1 + 2*(r/(1-r)) = (1+r)/(1-r) := by field_simp; ring
  have h'' : 1 - r^2 = (1-r)*(1+r) := by ring
  unfold rate
  rw [h, h', h'']
  field_simp

theorem scalar_below {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) : rate s ≤ Real.log (1+s) := by
  have ht : 0 < s*(1+s) := by positivity
  obtain ⟨hp, he, -, -⟩ := par_spec ht
  have hB := (below_iff ht).mp (below_two.mono ht (by nlinarith))
  have : par (s*(1+s)) = s := by
    have : (par (s*(1+s)) - s) * (1 + par (s*(1+s)) + s) = 0 := by linear_combination he
    rcases mul_eq_zero.mp this with h | h <;> linarith
  rwa [this] at hB

theorem count_single (z : R → ℝ) (i : R) : FreeLabel.count G m z {i} = z i + mass m i := by
  rw [count_row (mem_singleton_self i)]
  simp [count_empty, mass]

theorem count_off_le (hm : ∀ v, 0 ≤ m v) {z : R → ℝ} (hz : ∀ r, 0 ≤ z r) (A : Finset R)
    (v : Σ r, L r) : FreeLabel.count G (off (nbr G v) m) z A ≤ FreeLabel.count G m z A := by
  rw [← free_eq_off]
  linarith [blocked_nonneg (G := G) (A := A) hm hz v]

theorem count_le_erase {r : ℝ} (hr : 0 < r) (h1 : r < 1) (h : Partial G m) {A : Finset R} {k : R}
    (hk : k ∈ A) : FreeLabel.count G m (vac (r/(1-r)) m) A ≤
      (1+r^2)/r * FreeLabel.count G m (vac (r/(1-r)) m) (A.erase k) := by
  have hs : 0 < r/(1-r) := div_pos hr (by linarith)
  have hv := vac_pos hs h.rows
  have hK := count_pos (G := G) h.nonneg hv (A.erase k)
  rw [count_row hk]
  calc _ ≤ vac (r/(1-r)) m k * FreeLabel.count G m (vac (r/(1-r)) m) (A.erase k) +
        ∑ a, m ⟨k, a⟩ * FreeLabel.count G m (vac (r/(1-r)) m) (A.erase k) :=
        add_le_add_right (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (count_off_le h.nonneg (fun r => (hv r).le) _ _) (h.nonneg _)) _
    _ = (1/r - r + r * mass m k) * FreeLabel.count G m (vac (r/(1-r)) m) (A.erase k) := by
        rw [← sum_mul, vac_eq hr h1, mass]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hK.le
        have : (1+r^2)/r = 1/r - r + r*2 := by field_simp; ring
        rw [this]
        linarith [mul_le_mul_of_nonneg_left (h.rows k) hr.le]

/-! ### Scalar inequalities -/

theorem le_one_of_mul {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hb1

theorem del_one_mul {r y : ℝ} (hr : 0 < r) (hy : y ≤ 2) : del r 1 * (1/r - r + r*y) ≤ r^2 := by
  have h := del_pos hr 1
  have h1 : 1/r - r + r*y ≤ (1+r^2)/r := by
    have : (1+r^2)/r = 1/r - r + r*2 := by field_simp; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_left hy hr.le]
  refine (mul_le_mul_of_nonneg_left h1 h.le).trans_eq ?_
  rw [del_one hr]
  field_simp

theorem one_scalar {r x u : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) (hx0 : 0 ≤ x) (hx : x ≤ 2)
    (hu1 : u ≤ 1) (hux : u ≤ x) :
    ((1-r) + del r 1 * (min 1 (max (x-1) 0) * max (x-1) 0) + 2 * del r 1 * (1-u)) *
      (1/r - r + r*x) ≤ 1/r - r + r*x - u := by
  have hy := del_one_mul hr hx
  have hd := del_pos hr 1
  have hrr : r * (1/r) = 1 := by field_simp
  have hq : r^2 ≤ 1/4 := by nlinarith
  have hN : 0 < 1/r - r + r*x := by
    have : 2 ≤ 1/r := by rw [le_div_iff₀ hr]; linarith
    nlinarith
  set N := 1/r - r + r*x with hNdef
  have hrN : r*N = 1 - r^2 + r^2*x := by rw [hNdef]; linear_combination hrr
  set y := del r 1 * N with hydef
  have hy0 : 0 < y := mul_pos hd hN
  suffices h : u + y * (min 1 (max (x-1) 0) * max (x-1) 0) + 2*y*(1-u) ≤ r*N by
    have : ((1-r) + del r 1 * (min 1 (max (x-1) 0) * max (x-1) 0) + 2 * del r 1 * (1-u)) * N =
        N - r*N + y * (min 1 (max (x-1) 0) * max (x-1) 0) + 2*y*(1-u) := by rw [hydef]; ring
    linarith
  rw [hrN]
  have h3 := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hu1)
  rcases le_total x 1 with h | h
  · rw [max_eq_right (by linarith), mul_zero, mul_zero, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left hux (sq_nonneg r),
      mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hu1)]
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    have h4 : (x-1)*(x-1) ≤ x-1 := by nlinarith
    have h5 : y * ((x-1)*(x-1)) ≤ r^2 * (x-1) :=
      mul_le_mul hy h4 (mul_self_nonneg _) (sq_nonneg r)
    nlinarith [mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hu1)]

theorem two_scalar {r x y e H P : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) (hx0 : 0 ≤ x)
    (hy : y ≤ 2) (hex : e ≤ x) (hexy : e ≤ x*y) (hH0 : 0 ≤ H)
    (hP1 : P ≤ 1) (hPx : P ≤ x) (hH : H ≤ max (x - e + (y-1)) 0 * P) :
    (1/r - r + del r 1 * H) * (1/r - r + r*y) ≤ (1/r - r + r*x) * (1/r - r + r*y) - e := by
  have hrr : r * (1/r) = 1 := by field_simp
  have hq : r^2 ≤ 1/4 := by nlinarith
  have hD := mul_le_mul_of_nonneg_right (del_one_mul hr hy) hH0
  have hrN : r*(1/r - r + r*y) = 1 + r^2*(y-1) := by linear_combination hrr
  suffices h : r^2*H ≤ x*(1 + r^2*(y-1)) - e by
    rw [← hrN] at h
    linarith
  have hr0 := sq_nonneg r
  have key : H ≤ max (x - e + (y-1)) 0 ∧ H ≤ max (x - e + (y-1)) 0 * P :=
    ⟨hH.trans (mul_le_of_le_one_right (le_max_right _ _) hP1), hH⟩
  rcases le_total 1 y with h | h
  · rw [max_eq_left (by linarith)] at key
    have h3 : H ≤ (x-e) + (y-1)*x := by
      nlinarith [mul_le_mul_of_nonneg_left hP1 (sub_nonneg.mpr hex),
        mul_le_mul_of_nonneg_left hPx (sub_nonneg.mpr h)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hr0, mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hex)]
  · have h3 : x*(1-y) ≤ x-e := by linarith
    have h4 : 0 ≤ x*(1-y) := mul_nonneg hx0 (by linarith)
    have h5 := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hex)
    have h6 := mul_le_mul_of_nonneg_right hq h4
    rcases le_total (x - e + (y-1)) 0 with h' | h'
    · rw [max_eq_right h'] at key
      have : H = 0 := le_antisymm key.1 hH0
      rw [this]
      nlinarith
    · rw [max_eq_left h'] at key
      have h7 := mul_le_mul_of_nonneg_left key.1 hr0
      have h8 := mul_nonneg hr0 (sub_nonneg.mpr h)
      nlinarith

theorem prod_shift {ι : Type*} (B : Finset ι) {f u : ι → ℝ} (hf : ∀ k, f k ≤ 1)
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

omit [Fintype R] in
theorem room_bounds (hm : ∀ r, mass m r ≤ 2) (A : Finset R) :
    0 ≤ room G m A ∧ room G m A ≤ 1 := by
  obtain ⟨-, -, -, h4, h5⟩ := prod_shift A (f := fun i => mass m i - 1) (u := fun _ => 0)
    (fun k => by linarith [hm k]) (fun _ => le_rfl)
  have h1 : 0 ≤ min 1 (max (spare G m A) 0) := le_min zero_le_one (le_max_right _ _)
  exact ⟨mul_nonneg h1 h4, le_one_of_mul (min_le_left _ _) h4 h5⟩

theorem coeff_two {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ) (W : Finset ι → ℝ) :
    2 * coeff s u W 2 = ∑ i ∈ s, u i * ∑ k ∈ s.erase i, u k * W (insert k {i}) := by
  have h := pointed s 1 fun B => (∏ i ∈ B, u i) * W B
  norm_num at h
  rw [coeff, h, powersetCard_one, sum_map]
  refine sum_congr rfl fun i _ => ?_
  simp only [Embedding.coeFn_mk, sdiff_singleton_eq_erase, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [prod_insert (by simpa using ne_of_mem_erase hk), prod_singleton]
  ring

end Neutral

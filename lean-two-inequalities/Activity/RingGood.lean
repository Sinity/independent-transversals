import Activity.RingAvoid

/-! # The induction for avoidance with the ring correction -/

open Finset Function FreeLabel NTCoeff
open scoped Classical
namespace Neutral

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]

/-- The bound for one set of rows. -/
def RingGood (L : R → Type*) [∀ r, Fintype (L r)] (r : ℝ) (A : Finset R) : Prop :=
  ∀ (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ), Partial G m →
    ∀ S : Set (Σ r, L r), ∑ i ∈ A, mark S m i ≤ 1 →
      ((1-r) + del r #A * room G m A + 2 * del r #A * (1 - ∑ i ∈ A, mark S m i)) *
        FreeLabel.count G m (vac (r/(1-r)) m) A ≤ FreeLabel.count G (off S m) (vac (r/(1-r)) m) A

theorem ring_single {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) (i : R) : RingGood L r {i} := by
  intro G m h S hS
  have hu : mark S m i ≤ mass m i := by
    have := mass_off S m i
    have h0 : 0 ≤ mass (off S m) i := sum_nonneg fun a _ => off_nonneg h.nonneg S _
    linarith
  have hx0 : 0 ≤ mass m i := (mark_nonneg h.nonneg S i).trans hu
  rw [sum_singleton] at hS
  have := one_scalar hr h2 hx0 (h.rows i) hS hu
  simp only [count_single, card_singleton, sum_singleton, room, spare, prod_singleton, lk_self,
    zero_div, sub_zero, mass_off, vac_eq hr (show r < 1 by linarith)]
  convert this using 1 <;> ring

/-- Deleting one row, from the bound for the remaining rows. -/
theorem row_low {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) {A : Finset R} {i : R} (hi : i ∈ A)
    (ih : RingGood L r (A.erase i)) {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}
    (h : Partial G m) :
    (1/r - r + del r #(A.erase i) * (mass m i * room G m (A.erase i) +
      2 * (mass m i - ∑ k ∈ A.erase i, lk G m i k))) *
        FreeLabel.count G m (vac (r/(1-r)) m) (A.erase i) ≤
      FreeLabel.count G m (vac (r/(1-r)) m) A := by
  rw [count_row hi, vac_eq hr (show r < 1 by linarith)]
  have := sum_le_sum fun a (_ : a ∈ univ) => mul_le_mul_of_nonneg_left
    (ih G m h (nbr G ⟨i, a⟩) (load_part_le h _ _)) (h.nonneg ⟨i, a⟩)
  refine le_trans (le_of_eq ?_) (add_le_add_right this _)
  set K := FreeLabel.count G m (vac (r/(1-r)) m) (A.erase i)
  set d := del r #(A.erase i)
  have e : ∑ a, m ⟨i, a⟩ * (((1-r) + d * room G m (A.erase i) + 2 * d *
      (1 - ∑ k ∈ A.erase i, mark (nbr G ⟨i, a⟩) m k)) * K) =
      (((1-r) + d * room G m (A.erase i) + 2 * d) * mass m i -
        2 * d * ∑ k ∈ A.erase i, lk G m i k) * K := by
    rw [← sum_load, mass, mul_sum, mul_sum, ← sum_sub_distrib, sum_mul]
    exact sum_congr rfl fun a _ => by ring
  rw [e]
  ring

/-- Deleting a row of a system with at least three rows. -/
theorem row_many {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) {A : Finset R} {i : R} (hi : i ∈ A)
    (ih : RingGood L r (A.erase i)) {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}
    (h : Partial G m) (S : Set (Σ r, L r)) (hS : ∑ k ∈ A, mark S m k ≤ 1) :
    (1/r - r + del r #(A.erase i) * room G m A) *
        FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) (A.erase i) -
      FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) A ≤
    del r #(A.erase i) * (∑ k ∈ A.erase i, mark S m k) *
      FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) (A.erase i) := by
  have h1 : r < 1 := by linarith
  have h0 := h.strip S
  have hs : 0 < r/(1-r) := div_pos hr (by linarith)
  set G' := strip G S
  set m0 := off S m
  set K := FreeLabel.count G' m0 (vac (r/(1-r)) m0) (A.erase i)
  set d := del r #(A.erase i)
  have hd : 0 < d := del_pos hr _
  have hK : 0 < K := count_pos h0.nonneg (vac_pos hs h0.rows) _
  have hu0 := mark_nonneg h.nonneg S
  have hmass (k : R) : mass m0 k = mass m k - mark S m k := mass_off S m k
  have hx0 (k : R) : 0 ≤ mass m0 k := sum_nonneg fun a _ => h0.nonneg _
  set cr := ∑ k ∈ A.erase i, lk G' m0 i k with hcr
  have hℓ : 0 ≤ mass m0 i - cr := by
    rw [hcr, ← sum_load, mass, ← sum_sub_distrib]
    exact sum_nonneg fun a _ => by
      nlinarith [h0.nonneg ⟨i, a⟩, load_part_le h0 (A.erase i) ⟨i, a⟩]
  have low := row_low hr h2 hi ih h0
  -- the spare capacity
  have hσ : ∑ k ∈ A, mark S m k = ∑ k ∈ A.erase i, mark S m k + mark S m i :=
    (sum_erase_add A _ hi).symm
  have hspare : spare G m A ≤ spare G' m0 (A.erase i) + (mass m0 i - cr) := by
    have e1 : ∑ j ∈ A, ∑ k ∈ A, lk G' m0 j k ≤ ∑ j ∈ A, ∑ k ∈ A, lk G m j k :=
      sum_le_sum fun j _ => sum_le_sum fun k _ => lk_strip_le h.nonneg S j k
    rw [links_erase hi] at e1
    have e2 : ∑ k ∈ A, (mass m k - 1) =
        ∑ k ∈ A.erase i, (mass m0 k - 1) + ∑ k ∈ A.erase i, mark S m k + (mass m i - 1) := by
      rw [← sum_erase_add A _ hi, ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun k _ => by rw [hmass]; ring
    unfold spare
    rw [e2]
    linarith [hmass i]
  have hroom : room G m A - mass m0 i * room G' m0 (A.erase i) - 2 * (mass m0 i - cr) ≤
      ∑ k ∈ A.erase i, mark S m k := by
    obtain ⟨p1, p2, p3, -, -⟩ := prod_shift (A.erase i) (f := fun k => mass m k - 1)
      (u := mark S m) (fun k => by linarith [h.rows k]) hu0
    have e : ∏ k ∈ A.erase i, max (mass m0 k - 1) 0 =
        ∏ k ∈ A.erase i, max (mass m k - 1 - mark S m k) 0 :=
      prod_congr rfl fun k _ => by rw [hmass]; congr 1; ring
    unfold room
    rw [e, ← mul_prod_erase A _ hi]
    have hui : mark S m i ≤ 1 := by
      linarith [sum_nonneg fun k (_ : k ∈ A.erase i) => hu0 k]
    refine room_scalar (le_min zero_le_one (le_max_right _ _)) (min_le_left _ _) ?_
      (le_max_right _ _) (max_le (by linarith [h.rows i]) zero_le_one)
      (max_le (by linarith [hmass i]) (hx0 i)) (h0.rows i) p2 p3 p1 hℓ
      (sum_nonneg fun k _ => hu0 k)
    have : max (spare G m A) 0 ≤ max (spare G' m0 (A.erase i)) 0 + (mass m0 i - cr) :=
      max_le (hspare.trans (add_le_add_left (le_max_left _ _) _))
        (add_nonneg (le_max_right _ _) hℓ)
    rcases le_total 1 (max (spare G' m0 (A.erase i)) 0) with h' | h'
    · rw [min_eq_left h']
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h']
      exact (min_le_right _ _).trans this
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroom hd.le) hK.le
  linarith

/-- Deleting one of two rows. -/
theorem row_two {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) {i k : R} (hik : i ≠ k)
    {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}
    (h : Partial G m) (S : Set (Σ r, L r)) (hS : ∑ k ∈ {i, k}, mark S m k ≤ 1) :
    (1/r - r + del r 1 * room G m {i, k}) *
        FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) {k} ≤
      FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) {i, k} := by
  have h1 : r < 1 := by linarith
  have h0 := h.strip S
  set G' := strip G S
  set m0 := off S m
  have hu0 := mark_nonneg h.nonneg S
  have hmass (k : R) : mass m0 k = mass m k - mark S m k := mass_off S m k
  have hx0 (k : R) : 0 ≤ mass m0 k := sum_nonneg fun a _ => h0.nonneg _
  have hki : i ∉ ({k} : Finset R) := by simpa using hik
  rw [sum_pair hik] at hS
  have hc : FreeLabel.count G' m0 (vac (r/(1-r)) m0) {i, k} =
      (1/r - r + r * mass m0 i) * (1/r - r + r * mass m0 k) - lk G' m0 i k := by
    rw [count_insert hki]
    simp only [count_single, mass_off, vac_eq hr h1]
    have : ∑ a, m0 ⟨i, a⟩ * (1/r - r - (1-r) * mass m0 k +
        (mass m0 k - mark (nbr G' ⟨i, a⟩) m0 k)) =
        mass m0 i * (1/r - r + r * mass m0 k) - lk G' m0 i k := by
      rw [lk, show mass m0 i = ∑ a, m0 ⟨i, a⟩ from rfl, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [this]
    ring
  rw [hc, count_single, vac_eq hr h1,
    show 1/r - r - (1-r) * mass m0 k + mass m0 k = 1/r - r + r * mass m0 k by ring]
  have hsym : lk G m i k + lk G m k i = 2 * lk G m i k := by rw [lk_symm k i]; ring
  have hlk := lk_strip_le (G := G) h.nonneg S i k
  have hload (a : L i) : mark (nbr G' ⟨i, a⟩) m0 k ≤ 1 := by
    simpa using load_part_le h0 {k} ⟨i, a⟩
  have hmk (a : L i) : mark (nbr G' ⟨i, a⟩) m0 k ≤ mass m0 k := by
    have := mass_off (nbr G' ⟨i, a⟩) m0 k
    have h3 : 0 ≤ mass (off (nbr G' ⟨i, a⟩) m0) k :=
      sum_nonneg fun a _ => off_nonneg h0.nonneg _ _
    linarith
  have hP0 : 0 ≤ max (mass m i - 1) 0 * max (mass m k - 1) 0 :=
    mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hk1 : max (mass m k - 1) 0 ≤ 1 := max_le (by linarith [h.rows k]) zero_le_one
  refine two_scalar (P := max (mass m i - 1) 0 * max (mass m k - 1) 0) hr h2 (hx0 i)
    (h0.rows k) ?_ ?_ (room_bounds h.rows _).1 ?_ ?_ ?_
  · rw [lk, mass]
    exact sum_le_sum fun a _ => mul_le_of_le_one_right (h0.nonneg _) (hload a)
  · rw [lk, mass, sum_mul]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hmk a) (h0.nonneg _)
  · exact le_one_of_mul (max_le (by linarith [h.rows i]) zero_le_one) (le_max_right _ _) hk1
  · refine (mul_le_of_le_one_right (le_max_right _ _) hk1).trans (max_le ?_ (hx0 i))
    linarith [hmass i, hu0 k]
  · rw [room, prod_pair hik]
    refine mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (max_le_max ?_ le_rfl)) hP0
    simp only [spare, sum_pair hik, lk_self]
    linarith [hmass i, hmass k]

/-- **Avoidance with the ring correction**, for every nonempty set of rows. -/
theorem ring_avoid {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) {A : Finset R} (hA : A.Nonempty) :
    RingGood L r A := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    have h1 : r < 1 := by linarith
    obtain hcard | hcard : #A = 1 ∨ 2 ≤ #A := by have := hA.card_pos; omega
    · obtain ⟨i, rfl⟩ := card_eq_one.mp hcard
      exact ring_single hr h2 i
    intro G m h S hS
    have hs : 0 < r/(1-r) := div_pos hr (by linarith)
    have hs1 : r/(1-r) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    set G' := strip G S with hG'
    set m0 := off S m with hm0
    have h0 : Partial G' m0 := h.strip S
    set W : Finset R → ℝ := fun B => FreeLabel.count G' m0 (vac (r/(1-r)) m0) (A \ B) with hW
    set u : R → ℝ := mark S m with hu
    have hu0 : ∀ i, 0 ≤ u i := mark_nonneg h.nonneg S
    have hW0 (B : Finset R) : 0 < W B := count_pos h0.nonneg (vac_pos hs h0.rows) _
    have hmass (k : R) : mass m0 k = mass m k - u k := mass_off S m k
    have e1 : FreeLabel.count G' m (vac (r/(1-r)) m) A = poly A u W r := by
      rw [count_isolated, poly, show (fun k => vac (r/(1-r)) m k + mark S m k) =
        fun k => vac (r/(1-r)) m0 k + r * u k from funext fun k => by
          simp only [vac_eq hr h1, hmass, ← hu]; ring]
      exact count_add G' (vac (r/(1-r)) m0) (fun k => r * u k) A m0
    have e0 : FreeLabel.count G (off S m) (vac (r/(1-r)) m) A = poly A u W (-(1-r)) := by
      rw [← count_strip_off, poly, show vac (r/(1-r)) m =
        fun k => vac (r/(1-r)) m0 k + -(1-r) * u k from funext fun k => by
          simp only [vac_eq hr h1, hmass]; ring]
      exact count_add G' (vac (r/(1-r)) m0) (fun k => -(1-r) * u k) A m0
    have hins (B : Finset R) (i : R) : A \ insert i B = (A \ B).erase i := by
      ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    have hWi (i : R) : W {i} = FreeLabel.count G' m0 (vac (r/(1-r)) m0) (A.erase i) := by
      simp only [hW, sdiff_singleton_eq_erase]
    have hWe : W ∅ = FreeLabel.count G' m0 (vac (r/(1-r)) m0) A := by simp only [hW, sdiff_empty]
    obtain ⟨n, hn⟩ : ∃ n, #A = n+2 := ⟨#A - 2, by omega⟩
    have hce (i : R) (hi : i ∈ A) : #(A.erase i) = n+1 := by rw [card_erase_of_mem hi, hn]; rfl
    have hanti := del_anti hr h1.le
    have hc2 : 0 ≤ coeff A u W 2 := coeff_nonneg (fun i _ => hu0 i) (fun B _ => (hW0 B).le) 2
    have hc : 0 < (1+r^2)/r := by positivity
    have main : ∑ i ∈ A, u i * ((1/r - r + del r (n+1) * room G m A) * W {i} - W ∅) ≤
        2 * ((1+r^2)/r) * del r 2 * coeff A u W 2 := by
      rcases Nat.eq_zero_or_pos n with h' | h'
      · refine (sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hu0 i) ?_).trans
          (by have := (del_pos hr 2).le; positivity)
        obtain ⟨k, hk⟩ := card_eq_one.mp ((hce i hi).trans (by omega))
        have hik : i ≠ k := by
          rintro rfl
          exact notMem_erase i A (hk ▸ mem_singleton_self i)
        have hAe : A = {i, k} := by rw [← insert_erase hi, hk]
        rw [hWi, hWe, hk, h']
        have := row_two hr h2 hik h S (by rw [← hAe]; exact hS)
        rw [← hAe] at this
        linarith
      · calc _ ≤ ∑ i ∈ A, u i * (del r 2 * ((1+r^2)/r) *
              ∑ k ∈ A.erase i, u k * W (insert k {i})) := by
              refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hu0 i)
              have hne : (A.erase i).Nonempty := card_pos.mp (by rw [hce i hi]; omega)
              have := row_many hr h2 hi (ih _ (by rw [hce i hi]; omega) hne rfl) h S hS
              rw [hce i hi] at this
              rw [hWi, hWe]
              refine this.trans ?_
              have s1 : (∑ k ∈ A.erase i, u k) *
                  FreeLabel.count G' m0 (vac (r/(1-r)) m0) (A.erase i) ≤
                  (1+r^2)/r * ∑ k ∈ A.erase i, u k * W (insert k {i}) := by
                rw [sum_mul, mul_sum]
                refine sum_le_sum fun k hk => ?_
                rw [mul_left_comm]
                refine mul_le_mul_of_nonneg_left ?_ (hu0 k)
                simp only [hW, hins, sdiff_singleton_eq_erase]
                exact count_le_erase hr h1 h0 hk
              rw [mul_assoc, mul_assoc]
              refine mul_le_mul (hanti (by omega)) s1 (mul_nonneg
                (sum_nonneg fun k _ => hu0 k) ?_) (del_pos hr 2).le
              rw [← hWi]; exact (hW0 _).le
          _ = _ := by
              rw [show 2 * ((1+r^2)/r) * del r 2 * coeff A u W 2 =
                del r 2 * ((1+r^2)/r) * (2 * coeff A u W 2) by ring, coeff_two, mul_sum]
              exact sum_congr rfl fun i _ => by ring
    have hgood := avoid (L := L) hs (scalar_below hs hs1)
    have hpoly := ring_poly (s := A) (u := u) (W := W) (d := del r (n+2)) (d' := del r (n+1))
      (H := room G m A) hr h2 (fun i _ => hu0 i) hS (fun B _ => (hW0 B).le)
      (fun B _ i hi hiB => by
        simp only [hW, hins]
        have := (deletion hs (mem_sdiff.mpr ⟨hi, hiB⟩) (hgood _) h0).1
        rwa [rate_eq hr h1] at this)
      (room_bounds h.rows A).1 (room_bounds h.rows A).2 (del_pos hr _).le (del_pos hr _).le
      (hanti (by omega)) (del_rel hr (n+1)) main
    have hstrip := count_le_strip (G := G) (A := A) h.nonneg
      (fun k => (vac_pos hs h.rows k).le) S
    rw [← hG', e1] at hstrip
    rw [e0, hn]
    refine (mul_le_mul_of_nonneg_left hstrip ?_).trans hpoly
    have b1 := mul_nonneg (del_pos hr (n+2)).le (room_bounds (G := G) h.rows A).1
    have b2 := mul_nonneg (del_pos hr (n+2)).le (sub_nonneg.mpr hS)
    linarith

end Neutral

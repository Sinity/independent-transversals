import Activity.RingUpperGood

/-! # Avoidance with the ring correction, from `r = 1/2` up to the threshold -/

open Finset Function FreeLabel NTCoeff
open scoped Classical
namespace Neutral

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]

omit [Fintype R] in
theorem triple_sets {i k l : R} (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) :
    ({i, k, l} : Finset R).erase i = {k, l} ∧ ({i, k, l} : Finset R).erase k = {i, l} ∧
    ({i, k, l} : Finset R).erase l = {i, k} ∧ ({i, k, l} : Finset R) \ {k, l} = {i} ∧
    ({i, k, l} : Finset R) \ {i, l} = {k} ∧ ({i, k, l} : Finset R) \ {i, k} = {l} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- **Avoidance with the ring correction** up to the threshold, for every nonempty set of rows. -/
theorem up_avoid {r : ℝ} (hr2 : 1/2 ≤ r) (h1 : r < 1)
    (hL : rate (r/(1-r)) ≤ Real.log (1+r/(1-r))) {A : Finset R} (hA : A.Nonempty) :
    UpGood L r A := by
  have hr : 0 < r := by linarith
  have hr1 := upper_bound hr h1 hL
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    subst hn
    obtain hcard | hcard : #A = 1 ∨ 2 ≤ #A := by have := hA.card_pos; omega
    · obtain ⟨i, rfl⟩ := card_eq_one.mp hcard
      exact up_single hr h1 i
    intro G m h S hS
    have hs : 0 < r/(1-r) := div_pos hr (sub_pos.mpr h1)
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
    have ihe (i : R) (hi : i ∈ A) : UpGood L r (A.erase i) :=
      ih _ (by rw [hce i hi]; omega) (card_pos.mp (by rw [hce i hi]; omega)) rfl
    have hanti := del_anti hr h1.le
    have hc2 : 0 ≤ coeff A u W 2 := coeff_nonneg (fun i _ => hu0 i) (fun B _ => (hW0 B).le) 2
    have hc : 0 < (1+r^2)/r := by positivity
    have hroom := room_bounds (G := G) h.rows A
    have hgood := avoid (L := L) hs hL
    have hdW : ∀ B ⊆ A, ∀ i ∈ A, i ∉ B → W (insert i B) ≤ r/(1-r^2) * W B := by
      intro B _ i hi hiB
      simp only [hW, hins]
      have := (deletion hs (mem_sdiff.mpr ⟨hi, hiB⟩) (hgood _) h0).1
      rwa [rate_eq hr h1] at this
    have hdel (i : R) (hi : i ∈ A) : (1/r - r) * W {i} - W ∅ ≤ 0 := by
      rw [hWi, hWe]
      have := up_delete hr2 hr1 hi (by rw [hce i hi]; omega) (ihe i hi) h0
      linarith
    have drop (i : R) (hi : i ∈ A) (hn1 : 1 ≤ n) := by
      have := up_drop hr h1 hi ((gain_del hr2 hr1).2 _ (by rw [hce i hi]; omega)) (ihe i hi) h S hS
      rw [hce i hi, ← hWi, ← hWe] at this
      exact this
    -- it is enough to bound the polynomial
    suffices hpoly : ((1-r) + del r (n+2) * room G m A +
        (1-r)*(r - del r (n+2)) * (1 - ∑ i ∈ A, u i)) * poly A u W r ≤ poly A u W (-(1-r)) by
      have hstrip := count_le_strip (G := G) (A := A) h.nonneg
        (fun k => (vac_pos hs h.rows k).le) S
      rw [← hG', e1] at hstrip
      rw [e0, hn]
      refine (mul_le_mul_of_nonneg_left hstrip ?_).trans hpoly
      have b1 := mul_nonneg (del_pos hr (n+2)).le hroom.1
      have b2 : 0 ≤ (1-r)*(r - del r (n+2)) :=
        (del_pos hr _).le.trans ((gain_del hr2 hr1).1 (n+2) (by omega))
      have b3 := mul_nonneg b2 (sub_nonneg.mpr hS)
      linarith
    have hdr : del r (n+2) ≤ r := hanti (Nat.zero_le _)
    have step (Q : ℝ) (hQ : 0 ≤ Q)
        (main : ∑ i ∈ A, u i * ((1/r - r + del r (n+1) * room G m A) * W {i} - W ∅) ≤
          Q * coeff A u W 2)
        (num : r*Q + 6/5*r^2*del r (n+2) ≤ 2*((1-r)*((1-r)-r^2))/(n+2:ℕ)) :
        ((1-r) + del r (n+2) * room G m A + (1-r)*(r - del r (n+2)) * (1 - ∑ i ∈ A, u i)) *
          poly A u W r ≤ poly A u W (-(1-r)) :=
      up_poly (s := A) (u := u) (W := W) hr2 hr1 hL hcard (fun i _ => hu0 i) hS
        (fun B _ => (hW0 B).le) hdW hroom.1 hroom.2 (del_pos hr _).le (del_pos hr _).le hdr
        (del_rel hr (n+1)) hQ main (by rw [hn]; exact num)
    obtain ⟨-, d2, d3, -⟩ := upper_del hr2 hr1
    match n, hn, hce, drop, hdr, step with
    | 0, hn, hce, drop, hdr, step =>
      refine step 0 le_rfl ?_ (num_two hr2 hr1)
      rw [zero_mul]
      refine sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hu0 i) ?_
      obtain ⟨k, hk⟩ := card_eq_one.mp (hce i hi)
      have hik : i ≠ k := by
        rintro rfl
        exact notMem_erase i A (hk ▸ mem_singleton_self i)
      have hAe : A = {i, k} := by rw [← insert_erase hi, hk]
      rw [hWi, hWe, hk]
      have := up_two hr h1 (by nlinarith) hik h S (by rw [← hAe]; exact hS)
      rw [← hAe] at this
      simp only [zero_add]
      linarith
    | 1, hn, hce, drop, hdr, step =>
      by_cases hfull : ∀ i ∈ A, 1 ≤ mass m i
      swap
      · -- a row of mass below one: no correction
        push Not at hfull
        obtain ⟨i, hi, hlt⟩ := hfull
        have hz : room G m A = 0 := by
          rw [room, prod_eq_zero hi (max_eq_right (by linarith)), mul_zero]
        refine step 0 le_rfl ?_ ?_
        · rw [zero_mul, hz, mul_zero, add_zero]
          exact sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hu0 i) (hdel i hi)
        · obtain ⟨-, q, m⟩ := upper_sq hr2 hr1
          have := mul_le_mul q d3 (del_pos hr 3).le (by norm_num)
          push_cast
          norm_num
          linarith
      obtain ⟨i, k, l, hik, hil, hkl, rfl⟩ := card_eq_three.mp hn
      have hi : i ∈ ({i, k, l} : Finset R) := by simp
      have hk : k ∈ ({i, k, l} : Finset R) := by simp
      have hl : l ∈ ({i, k, l} : Finset R) := by simp
      obtain ⟨ei, ek, el, si, sk, sl⟩ := triple_sets hik hil hkl
      have hsum : ∑ j ∈ {i, k, l}, u j = u i + u k + u l := by
        rw [sum_insert (by simp [hik, hil]), sum_pair hkl, add_assoc]
      set b : R → ℝ := fun j => max (mass m j - 1) 0 with hb
      have bi : b i = mass m i - 1 := max_eq_left (by linarith [hfull i hi])
      have bk : b k = mass m k - 1 := max_eq_left (by linarith [hfull k hk])
      have bl : b l = mass m l - 1 := max_eq_left (by linarith [hfull l hl])
      have b0 (j : R) : 0 ≤ b j := le_max_right _ _
      have b1 (j : R) : b j ≤ 1 := max_le (by linarith [h.rows j]) zero_le_one
      have hS' : u i + u k + u l ≤ 1 := by rw [← hsum]; exact hS
      have hR : room G m {i, k, l} =
          min 1 (max (spare G m {i, k, l}) 0) * (b i * b k * b l) := by
        rw [room, prod_insert (by simp [hik, hil]), prod_pair hkl, mul_assoc]
      have P0 : 0 ≤ b i * b k * b l := mul_nonneg (mul_nonneg (b0 i) (b0 k)) (b0 l)
      have pp {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
          x*y ≤ 1 := (mul_le_of_le_one_left hy hx1).trans hy1
      have Pi : b i * b k * b l ≤ mass m0 i := by
        rw [mul_assoc, hmass]
        have := mul_le_of_le_one_right (b0 i) (pp (b0 k) (b1 k) (b0 l) (b1 l))
        linarith [hu0 k, hu0 l]
      have Pk : b i * b k * b l ≤ mass m0 k := by
        rw [mul_comm (b i), mul_assoc, hmass]
        have := mul_le_of_le_one_right (b0 k) (pp (b0 i) (b1 i) (b0 l) (b1 l))
        linarith [hu0 i, hu0 l]
      have Pl : b i * b k * b l ≤ mass m0 l := by
        rw [mul_comm, hmass]
        have := mul_le_of_le_one_right (b0 l) (pp (b0 i) (b1 i) (b0 k) (b1 k))
        linarith [hu0 i, hu0 k]
      have mi : mass m0 i = 1 + b i - u i := by rw [hmass, bi]; ring
      have mk : mass m0 k = 1 + b k - u k := by rw [hmass, bk]; ring
      have ml : mass m0 l = 1 + b l - u l := by rw [hmass, bl]; ring
      have D1 := up_row_three hr2 hr1 hi hkl ei (ihe i hi) h S hS P0 Pi
      have D2 := up_row_three hr2 hr1 hk hil ek (ihe k hk) h S hS P0 Pk
      have D3 := up_row_three hr2 hr1 hl hik el (ihe l hl) h S hS P0 Pl
      have ha (x y : ℝ) : 1+x-y-1 = x-y := by ring
      rw [← hWi, ← hWe] at D1 D2 D3
      simp only [← hm0, mi, mk, ml, ha] at D1 D2 D3
      have single (j : R) : FreeLabel.count G' m0 (vac (r/(1-r)) m0) {j} =
          1/r + r*(mass m0 j - 1) := by rw [count_single, vac_add hr h1]
      have key := three_poly (W := W) (b := b) (u := u) hik hil hkl hr2 hr1
        (del_pos hr 3).le d3 (del_rel hr 2)
        (show 0 ≤ min 1 (max (spare G m {i, k, l}) 0) from
          le_min zero_le_one (le_max_right _ _)) (min_le_left _ _) hu0 hS' b0 b1
        (fun B => (hW0 B).le)
        (by simp only [hW]; rw [si, single, mi]; ring)
        (by simp only [hW]; rw [sk, single, mk]; ring)
        (by simp only [hW]; rw [sl, single, ml]; ring)
        (by simp only [hW, sdiff_self]; exact FreeLabel.count_empty)
        D1
        D2
        D3
      rw [← hR] at key
      exact up_last hr2 hr1 (fun i _ => hu0 i) hS (fun B _ => (hW0 B).le) hdW hroom.2
        (del_pos hr _).le hdr key
    | 2, hn, hce, drop, hdr, step =>
      set sh := share A (fun k => max (mass m k - 1) 0)
        (fun k => max (mass m k - 1 - mark S m k) 0) with hsh
      have sh0 (i k : R) : 0 ≤ sh i k := le_max_right _ _
      have hg0 : 0 ≤ min 1 (max (spare G m A) 0) := le_min zero_le_one (le_max_right _ _)
      have hd3 := del_pos hr 3
      refine step ((1+r^2)/r * del r 3) (by positivity) ?_ (num_four hr2 hr1)
      have t (i : R) (hi : i ∈ A) : u i * ((1/r - r + del r 3 * room G m A) * W {i} - W ∅) ≤
          (1+r^2)/r * del r 3 * ∑ k ∈ A.erase i, u i * u k * sh i k * W (insert k {i}) := by
        have a1 := drop i hi (by norm_num)
        have a2 := drop_four hn hi h S hS hg0 (min_le_left _ _)
        have a3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a2 hd3.le) (hW0 {i}).le
        have a4 : (∑ k ∈ A.erase i, u k * sh i k) * W {i} ≤
            (1+r^2)/r * ∑ k ∈ A.erase i, u k * sh i k * W (insert k {i}) := by
          rw [sum_mul, mul_sum]
          refine sum_le_sum fun k hk => ?_
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hu0 k) (sh0 i k))
          simp only [hW, hins, sdiff_singleton_eq_erase]
          exact count_le_erase hr h1 h0 hk
        have a5 := mul_le_mul_of_nonneg_left a4 hd3.le
        have a6 : (1/r - r + del r 3 * room G m A) * W {i} - W ∅ ≤
            (1+r^2)/r * del r 3 * ∑ k ∈ A.erase i, u k * sh i k * W (insert k {i}) := by
          linarith
        refine (mul_le_mul_of_nonneg_left a6 (hu0 i)).trans_eq ?_
        rw [mul_left_comm, mul_sum]
        congr 1
        exact sum_congr rfl fun k _ => by ring
      refine (sum_le_sum t).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have b2 := pair_symm A fun i k => u i * u k * sh i k * W (insert k {i})
      have b3 : ∑ i ∈ A, ∑ k ∈ A.erase i, u i * u k * sh i k * W (insert k {i}) +
          ∑ i ∈ A, ∑ k ∈ A.erase i, u k * u i * sh k i * W (insert i {k}) ≤
          2 * coeff A u W 2 := by
        rw [coeff_two, ← sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        rw [← sum_add_distrib, mul_sum]
        refine sum_le_sum fun k hk => ?_
        have c1 : sh i k + sh k i ≤ 1 := by
          refine share_add (u := u) hn (fun j => le_max_right _ _) (fun j => ?_) (fun j => ?_)
            (fun j => ?_) hS hi hk
          · exact max_le_max (by linarith [hu0 j]) le_rfl
          · exact max_le (by linarith [h.rows j]) zero_le_one
          · exact max_le (by linarith [le_max_left (mass m j - 1 - mark S m j) 0])
              (add_nonneg (le_max_right _ _) (hu0 j))
        have c2 : (insert i {k} : Finset R) = insert k {i} := pair_comm i k
        have c3 : 0 ≤ u i * u k * W (insert k {i}) :=
          mul_nonneg (mul_nonneg (hu0 i) (hu0 k)) (hW0 _).le
        have := mul_le_mul_of_nonneg_left c1 c3
        rw [c2]
        linarith
      linarith
    | n+3, hn, hce, drop, hdr, step =>
      have hd := del_pos hr (n+4)
      refine step (2*((1+r^2)/r * del r (n+4))) (by positivity) ?_
        (num_many hr2 hr1 (n := n+4) (by omega))
      have t (i : R) (hi : i ∈ A) : u i * ((1/r - r + del r (n+4) * room G m A) * W {i} - W ∅) ≤
          (1+r^2)/r * del r (n+4) * (u i * ∑ k ∈ A.erase i, u k * W (insert k {i})) := by
        have hui : mark S m i ≤ 1 :=
          (single_le_sum (fun k _ => hu0 k) hi).trans hS
        have a1 := drop i hi (by omega)
        have a2 := drop_many (B := A.erase i) (i := i) h S hui
          (show 0 ≤ min 1 (max (spare G m A) 0) from le_min zero_le_one (le_max_right _ _))
          (min_le_left _ _)
        have a3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a2 hd.le) (hW0 {i}).le
        have a4 : (∑ k ∈ A.erase i, u k) * W {i} ≤
            (1+r^2)/r * ∑ k ∈ A.erase i, u k * W (insert k {i}) := by
          rw [sum_mul, mul_sum]
          refine sum_le_sum fun k hk => ?_
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (hu0 k)
          simp only [hW, hins, sdiff_singleton_eq_erase]
          exact count_le_erase hr h1 h0 hk
        have a5 := mul_le_mul_of_nonneg_left a4 hd.le
        have a6 : (1/r - r + del r (n+4) * room G m A) * W {i} - W ∅ ≤
            (1+r^2)/r * del r (n+4) * ∑ k ∈ A.erase i, u k * W (insert k {i}) := by
          linarith
        exact (mul_le_mul_of_nonneg_left a6 (hu0 i)).trans_eq (by ring)
      refine (sum_le_sum t).trans (le_of_eq ?_)
      rw [← mul_sum, ← coeff_two]
      ring

end Neutral

import Total.Step

/-!
# Marks in two rows are avoided with a larger probability

Rows of mass two, marks of mass one in at least two rows. The published bound is then strict. The cases
follow the published proofs `ring_avoid` and `up_avoid`.
-/

open Finset Function FreeLabel NTCoeff Neutral
open scoped Classical
namespace Total.Row

lemma poly_two {ι : Type*} [DecidableEq ι] {i k : ι} (hik : i ≠ k) (u : ι → ℝ) (W : Finset ι → ℝ)
    (t : ℝ) : poly {i, k} u W t = W ∅ + t*(u i * W {i} + u k * W {k}) +
      t^2*(u i * u k * W {i, k}) := by
  have h1 : i ∉ ({k} : Finset ι) := by simpa using hik
  have h3 : ({k} : Finset ι) = insert k ∅ := rfl
  unfold poly
  rw [sum_powerset_insert h1, h3, sum_powerset_insert (notMem_empty k),
    sum_powerset_insert (notMem_empty k)]
  simp only [powerset_empty, sum_singleton, insert_empty_eq, prod_empty, prod_singleton,
    prod_insert h1]
  ring

lemma coeff_two_pos {ι : Type*} [DecidableEq ι] {s : Finset ι} {u : ι → ℝ} {W : Finset ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hW : ∀ B, 0 < W B) {i k : ι} (hi : i ∈ s) (hk : k ∈ s) (hik : i ≠ k)
    (ui : 0 < u i) (uk : 0 < u k) : 0 < coeff s u W 2 := by
  have h := coeff_two s u W
  have : 0 < ∑ i ∈ s, u i * ∑ k ∈ s.erase i, u k * W (insert k {i}) := by
    refine sum_pos' (fun j _ ↦ mul_nonneg (hu j) (sum_nonneg fun l _ ↦
      mul_nonneg (hu l) (hW _).le)) ⟨i, hi, mul_pos ui ?_⟩
    exact sum_pos' (fun l _ ↦ mul_nonneg (hu l) (hW _).le)
      ⟨k, mem_erase.mpr ⟨hik.symm, hk⟩, mul_pos uk (hW _)⟩
  linarith

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-- `count_le_erase` with the mass of the row. -/
theorem count_le_erase' {r : ℝ} (hr : 0 < r) (h1 : r < 1) (h : Partial G m) {A : Finset R} {k : R}
    (hk : k ∈ A) : FreeLabel.count G m (vac (r/(1-r)) m) A ≤
      (1/r - r + r * mass m k) * FreeLabel.count G m (vac (r/(1-r)) m) (A.erase k) := by
  have hv := vac_pos (div_pos hr (sub_pos.mpr h1)) h.rows
  rw [count_row hk]
  calc _ ≤ vac (r/(1-r)) m k * FreeLabel.count G m (vac (r/(1-r)) m) (A.erase k) +
        ∑ a, m ⟨k, a⟩ * FreeLabel.count G m (vac (r/(1-r)) m) (A.erase k) :=
        add_le_add_right (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (count_off_le h.nonneg (fun r ↦ (hv r).le) _ _) (h.nonneg _)) _
    _ = _ := by rw [← sum_mul, vac_eq hr h1, mass]; ring

/-- The counts of the remaining labels, without the rows of `B`. -/
noncomputable def rest (r : ℝ) (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)
    (S : Set (Σ r, L r)) (A B : Finset R) : ℝ :=
  FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) (A \ B)

section
variable {r : ℝ} (S : Set (Σ r, L r)) (A : Finset R)

lemma rest_empty : rest r G m S A ∅ =
    FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) A := by rw [rest, sdiff_empty]

lemma rest_single (i : R) : rest r G m S A {i} =
    FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) (A.erase i) := by
  rw [rest, sdiff_singleton_eq_erase]

lemma rest_insert (B : Finset R) (i : R) : rest r G m S A (insert i B) =
    FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) ((A \ B).erase i) := by
  rw [rest]
  congr 1
  ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto

lemma rest_pos (hr : 0 < r) (h1 : r < 1) (h : Partial G m) (B : Finset R) :
    0 < rest r G m S A B :=
  FreeLabel.count_pos (h.strip S).nonneg
    (vac_pos (div_pos hr (sub_pos.mpr h1)) (h.strip S).rows) _

lemma poly_marked (hr : 0 < r) (h1 : r < 1) :
    FreeLabel.count (strip G S) m (vac (r/(1-r)) m) A = poly A (mark S m) (rest r G m S A) r := by
  rw [count_isolated, poly, show (fun k ↦ vac (r/(1-r)) m k + mark S m k) =
    fun k ↦ vac (r/(1-r)) (off S m) k + r * mark S m k from funext fun k ↦ by
      simp only [vac_eq hr h1, mass_off]; ring]
  exact count_add _ _ (fun k ↦ r * mark S m k) A _

lemma poly_off (hr : 0 < r) (h1 : r < 1) :
    FreeLabel.count G (off S m) (vac (r/(1-r)) m) A =
      poly A (mark S m) (rest r G m S A) (-(1-r)) := by
  rw [← count_strip_off, poly, show vac (r/(1-r)) m =
    fun k ↦ vac (r/(1-r)) (off S m) k + -(1-r) * mark S m k from funext fun k ↦ by
      simp only [vac_eq hr h1, mass_off]; ring]
  exact count_add _ _ (fun k ↦ -(1-r) * mark S m k) A _

lemma rest_deletion (hr : Range r) (h : Partial G m) : ∀ B ⊆ A, ∀ i ∈ A, i ∉ B →
    rest r G m S A (insert i B) ≤ r/(1-r^2) * rest r G m S A B := by
  intro B _ i hi hiB
  have hs := div_pos hr.pos (sub_pos.mpr hr.lt_one)
  rw [rest_insert]
  have := (deletion hs (mem_sdiff.mpr ⟨hi, hiB⟩) (avoid (L := L) hs hr.log _) (h.strip S)).1
  rwa [rate_eq hr.pos hr.lt_one] at this

/-- Two rows. -/
theorem spread_two (hr : Range r) (h : Partial G m) {i k : R} (hik : i ≠ k)
    (hroom : room G m {i, k} = 1) (hS : ∑ j ∈ {i, k}, mark S m j = 1)
    (ui : 0 < mark S m i) (uk : 0 < mark S m k) :
    ((1-r) + del r 2) * poly {i, k} (mark S m) (rest r G m S {i, k}) r <
      poly {i, k} (mark S m) (rest r G m S {i, k}) (-(1-r)) := by
  have h0 := hr.pos
  have h1 := hr.lt_one
  have e1 : ({i, k} : Finset R).erase i = {k} := by grind
  have e2 : ({i, k} : Finset R).erase k = {i} := by grind
  have two {i k : R} (hik : i ≠ k) (hroom : room G m {i, k} = 1)
      (hS : ∑ j ∈ {i, k}, mark S m j = 1) : (1/r - r + del r 1) *
        FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) {k} ≤
      FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) {i, k} := by
    have : (1/r - r + del r 1 * room G m {i, k}) *
        FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) {k} ≤
      FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) {i, k} := by
      rcases le_total r (1/2) with h2 | h2
      · exact row_two h0 h2 hik h S hS.le
      · have := (upper_sq h2 (upper_bound h0 h1 hr.log)).2.1
        exact up_two h0 h1 (by linarith) hik h S hS.le
    rwa [hroom, mul_one] at this
  have D1 := two hik hroom hS
  have D2 := two hik.symm (by rwa [pair_comm]) (by rwa [pair_comm])
  rw [pair_comm k i] at D2
  have f1 := rest_single (r := r) (G := G) (m := m) S {i, k} i
  have f2 := rest_single (r := r) (G := G) (m := m) S {i, k} k
  rw [e1] at f1
  rw [e2] at f2
  rw [← f1, ← rest_empty] at D1
  rw [← f2, ← rest_empty] at D2
  have w1 := rest_pos S {i, k} h0 h1 h {i}
  have w2 := rest_pos S {i, k} h0 h1 h {k}
  have w3 := rest_pos S {i, k} h0 h1 h {i, k}
  rw [sum_pair hik] at hS
  rw [poly_two hik, poly_two hik]
  set W := rest r G m S {i, k}
  set u := mark S m i
  set v := mark S m k
  have hrel := del_rel h0 1
  have dp := del_pos h0 2
  have dp1 := del_pos h0 1
  norm_num only [Nat.reduceAdd] at hrel
  have a1 : ((1-r) + del r 2)*r + (1-r) = (1-((1-r) + del r 2)) * (1/r - r + del r 1) := by
    have hrr : r * (1/r) = 1 := by field_simp
    linear_combination hrel - hrr
  have a2 : 0 < 1-((1-r) + del r 2) := by
    have := (del_anti h0 h1.le (show 1 ≤ 2 by norm_num)).trans_lt
      (show del r 1 < r by rw [del_one h0, div_lt_iff₀ (by positivity)]; nlinarith [pow_pos h0 3])
    linarith
  have a3 : (1/r - r + del r 1) * (u * W {i} + v * W {k}) ≤ W ∅ := by
    have t1 := mul_le_mul_of_nonneg_left D1 ui.le
    have t2 := mul_le_mul_of_nonneg_left D2 uk.le
    have : u * W ∅ + v * W ∅ = W ∅ := by rw [← add_mul, hS, one_mul]
    linarith
  have a4 := mul_le_mul_of_nonneg_left a3 a2.le
  have a5 : ((1-r) + del r 2)*r^2 < (1-r)^2 := by
    rcases le_total r (1/2) with h2 | h2
    · have : 4 * del r 2 ≤ r := by
        rw [del_two h0, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        have : r^4 ≤ (1/2)^4 := pow_le_pow_left₀ h0.le h2 4
        nlinarith [mul_le_mul_of_nonneg_left this h0.le, pow_pos h0 3, pow_pos h0 5]
      have : ((1-r) + del r 2)*r^2 < 1*r^2 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      nlinarith
    · have hb := upper_bound h0 h1 hr.log
      have q := (upper_sq h2 hb).2.1
      have d2 := (upper_del h2 hb).2.1
      have := mul_le_mul (show (1-r) + del r 2 ≤ 542/1000 by linarith) q (sq_nonneg r)
        (by norm_num)
      nlinarith
  have a6 := mul_lt_mul_of_pos_right a5 (mul_pos (mul_pos ui uk) w3)
  linear_combination a4 + a6 + (u * W {i} + v * W {k}) * a1

/-- At least three rows, below `r = 1/2`. -/
theorem spread_ring (hr : Range r) (h2 : r ≤ 1/2) (h : Partial G m)
    (hm : ∀ j ∈ A, mass m j = 2) (hA : 3 ≤ #A) (hroom : room G m A = 1)
    (hS : ∑ j ∈ A, mark S m j = 1) {i k : R} (hi : i ∈ A) (hk : k ∈ A) (hik : i ≠ k)
    (ui : 0 < mark S m i) (uk : 0 < mark S m k) :
    ((1-r) + del r #A) * poly A (mark S m) (rest r G m S A) r <
      poly A (mark S m) (rest r G m S A) (-(1-r)) := by
  have h0 := hr.pos
  have h1 := hr.lt_one
  obtain ⟨n, hn⟩ : ∃ n, #A = n+2 := ⟨#A - 2, by omega⟩
  have hu0 := mark_nonneg h.nonneg S
  have hW := rest_pos S A h0 h1 h
  have hanti := del_anti h0 h1.le
  have dstrict : del r 3 < del r 2 := by
    rw [del, div_lt_iff₀ (by have := del_pos h0 2; positivity)]
    have := del_pos h0 2
    nlinarith [mul_pos h0 this, mul_pos (mul_pos h0 this) this, mul_pos (mul_pos h0 h0) this]
  rw [hn]
  refine ring_poly_lt (d' := del r (n+1)) h0 h2 (fun j _ ↦ hu0 j) hS (fun B _ ↦ hW B)
    (rest_deletion S A hr h) (del_pos h0 _) (del_pos h0 _)
    ((hanti (by omega)).trans_lt dstrict) (del_rel h0 (n+1)) ?_
  set u := mark S m
  have hd := del_pos h0 (n+1)
  have t (j : R) (hj : j ∈ A) : u j * ((1/r - r + del r (n+1)) * rest r G m S A {j} -
      rest r G m S A ∅) ≤ del r (n+1) *
        ∑ l ∈ A.erase j, u j * (u l * (((1+r^2)/r - r * u l) * rest r G m S A (insert l {j}))) := by
    have hc : #(A.erase j) = n+1 := by rw [card_erase_of_mem hj, hn]; rfl
    have a1 := row_many h0 h2 hj (ring_avoid h0 h2 (card_pos.mp (by omega))) h S hS.le
    rw [hc, hroom, mul_one, ← rest_single, ← rest_empty] at a1
    have a2 : (∑ l ∈ A.erase j, u l) * rest r G m S A {j} ≤
        ∑ l ∈ A.erase j, u l * (((1+r^2)/r - r * u l) * rest r G m S A (insert l {j})) := by
      rw [sum_mul]
      refine sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left ?_ (hu0 l)
      rw [rest_insert, rest_single, sdiff_singleton_eq_erase]
      refine (count_le_erase' h0 h1 (h.strip S) hl).trans_eq ?_
      rw [mass_off, hm l (mem_of_mem_erase hl)]
      congr 1
      field_simp
      ring
    have pull : ∑ l ∈ A.erase j, u j * (u l * (((1+r^2)/r - r * u l) *
        rest r G m S A (insert l {j}))) = u j * ∑ l ∈ A.erase j, u l * (((1+r^2)/r - r * u l) *
          rest r G m S A (insert l {j})) := (mul_sum _ _ _).symm
    rw [pull, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (a1.trans ?_) (hu0 j)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left a2 hd.le
  have c2 := coeff_two_pos hu0 hW hi hk hik ui uk
  have cc : 0 < (1+r^2)/r := by positivity
  refine (sum_le_sum t).trans_lt ?_
  rw [← mul_sum]
  calc _ < del r (n+1) * ∑ j ∈ A, ∑ l ∈ A.erase j,
        u j * (u l * ((1+r^2)/r * rest r G m S A (insert l {j}))) := by
        refine mul_lt_mul_of_pos_left ?_ hd
        have le (j l : R) : u j * (u l * (((1+r^2)/r - r * u l) * rest r G m S A (insert l {j}))) ≤
            u j * (u l * ((1+r^2)/r * rest r G m S A (insert l {j}))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ?_ (hW _).le) (hu0 l)) (hu0 j)
          linarith [mul_nonneg h0.le (hu0 l)]
        refine sum_lt_sum (fun j _ ↦ sum_le_sum fun l _ ↦ le j l) ⟨i, hi, ?_⟩
        refine sum_lt_sum (fun l _ ↦ le i l) ⟨k, mem_erase.mpr ⟨hik.symm, hk⟩, ?_⟩
        refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_right ?_ (hW _)) uk) ui
        linarith [mul_pos h0 uk]
    _ = del r (n+1) * ((1+r^2)/r * (2 * coeff A u (rest r G m S A) 2)) := by
        rw [coeff_two, mul_sum _ _ ((1+r^2)/r)]
        refine congrArg (del r (n+1) * ·) (sum_congr rfl fun j _ ↦ ?_)
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun l _ ↦ by ring
    _ ≤ del r 2 * ((1+r^2)/r * (2 * coeff A u (rest r G m S A) 2)) :=
        mul_le_mul_of_nonneg_right (hanti (by omega)) (by positivity)
    _ = _ := by ring

/-- At least four rows, from `r = 1/2` on: the bound for the deletion of one row. -/
theorem up_loss (hr : Range r) (h2 : 1/2 ≤ r) (h : Partial G m) (hA : 3 ≤ #A)
    (hroom : room G m A = 1) (hS : ∑ j ∈ A, mark S m j = 1) {f : R → R → ℝ}
    (hf : ∀ j l, 0 ≤ f j l) (hloss : ∀ j ∈ A, min 1 (max (spare G m A) 0) *
      (max (mass m j - 1) 0 * ∏ k ∈ A.erase j, max (mass m k - 1) 0 -
        (mass m j - mark S m j) * ∏ k ∈ A.erase j, max (mass m k - 1 - mark S m k) 0) ≤
      ∑ l ∈ A.erase j, mark S m l * f j l) :
    ∑ j ∈ A, mark S m j * ((1/r - r + del r (#A-1)) * rest r G m S A {j} - rest r G m S A ∅) ≤
      (1+r^2)/r * del r (#A-1) * ∑ j ∈ A, ∑ l ∈ A.erase j,
        mark S m j * mark S m l * f j l * rest r G m S A (insert l {j}) := by
  have h0 := hr.pos
  have h1 := hr.lt_one
  have hb := upper_bound h0 h1 hr.log
  have hu0 := mark_nonneg h.nonneg S
  have hW := rest_pos S A h0 h1 h
  have hd := del_pos h0 (#A-1)
  rw [mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  have hc : #(A.erase j) = #A - 1 := card_erase_of_mem hj
  have hne : (A.erase j).Nonempty := card_pos.mp (by omega)
  have a1 := up_drop h0 h1 hj ((gain_del h2 hb).2 _ (by omega)) (up_avoid h2 h1 hr.log hne) h S hS.le
  rw [hc, hroom, mul_one, ← rest_single, ← rest_empty] at a1
  have a3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hloss j hj) hd.le) (hW {j}).le
  have a4 : (∑ l ∈ A.erase j, mark S m l * f j l) * rest r G m S A {j} ≤
      (1+r^2)/r * ∑ l ∈ A.erase j, mark S m l * f j l * rest r G m S A (insert l {j}) := by
    rw [sum_mul, mul_sum]
    refine sum_le_sum fun l hl ↦ ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hu0 l) (hf j l))
    rw [rest_insert, rest_single, sdiff_singleton_eq_erase]
    exact count_le_erase h0 h1 (h.strip S) hl
  have a5 := mul_le_mul_of_nonneg_left a4 hd.le
  have a6 : (1/r - r + del r (#A-1)) * rest r G m S A {j} - rest r G m S A ∅ ≤
      (1+r^2)/r * del r (#A-1) *
        ∑ l ∈ A.erase j, mark S m l * f j l * rest r G m S A (insert l {j}) := by linarith
  refine (mul_le_mul_of_nonneg_left a6 (hu0 j)).trans_eq ?_
  rw [mul_left_comm, mul_sum]
  congr 1
  exact sum_congr rfl fun l _ ↦ by ring

/-- At least five rows. -/
theorem spread_many (hr : Range r) (h2 : 1/2 ≤ r) (h : Partial G m) (hA : 5 ≤ #A)
    (hroom : room G m A = 1) (hS : ∑ j ∈ A, mark S m j = 1) {i k : R} (hi : i ∈ A) (hk : k ∈ A)
    (hik : i ≠ k) (ui : 0 < mark S m i) (uk : 0 < mark S m k) :
    ((1-r) + del r #A) * poly A (mark S m) (rest r G m S A) r <
      poly A (mark S m) (rest r G m S A) (-(1-r)) := by
  have h0 := hr.pos
  have h1 := hr.lt_one
  have hb := upper_bound h0 h1 hr.log
  have hu0 := mark_nonneg h.nonneg S
  have hW := rest_pos S A h0 h1 h
  have hloss := up_loss S A hr h2 h (by omega) hroom hS (f := fun _ _ ↦ 1)
    (fun _ _ ↦ zero_le_one) fun j hj ↦ by
      simp only [mul_one]
      exact drop_many h S ((single_le_sum (fun k _ ↦ hu0 k) hj).trans hS.le)
        (le_min zero_le_one (le_max_right _ _)) (min_le_left _ _)
  obtain ⟨n, hn⟩ : ∃ n, #A = n+1 := ⟨#A - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel] at hloss
  rw [hn]
  have hd := del_pos h0 n
  have hdr : del r (n+1) < r := by
    have := (del_anti h0 h1.le (show 1 ≤ n+1 by omega)).trans (upper_del h2 hb).1
    linarith
  refine up_poly_lt (Q := 2*((1+r^2)/r * del r n)) (δ := 1/(100*(n+1))) (d' := del r n) h2 hb
    hr.log (by omega) (fun j _ ↦ hu0 j) hS (fun B _ ↦ hW B) (rest_deletion S A hr h)
    (del_pos h0 _) hd hdr (del_rel h0 n) (by positivity) (by positivity)
    (coeff_two_pos hu0 hW hi hk hik ui uk) ?_ (by rw [hn]; exact num_many_margin h2 hb (by omega))
  refine hloss.trans (le_of_eq ?_)
  rw [show 2*((1+r^2)/r * del r n) * coeff A (mark S m) (rest r G m S A) 2 =
    (1+r^2)/r * del r n * (2 * coeff A (mark S m) (rest r G m S A) 2) by ring, coeff_two]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun l _ ↦ by ring

/-- Four rows. -/
theorem spread_four (hr : Range r) (h2 : 1/2 ≤ r) (h : Partial G m) (hA : #A = 4)
    (hroom : room G m A = 1) (hS : ∑ j ∈ A, mark S m j = 1) {i k : R} (hi : i ∈ A) (hk : k ∈ A)
    (hik : i ≠ k) (ui : 0 < mark S m i) (uk : 0 < mark S m k) :
    ((1-r) + del r #A) * poly A (mark S m) (rest r G m S A) r <
      poly A (mark S m) (rest r G m S A) (-(1-r)) := by
  have h0 := hr.pos
  have h1 := hr.lt_one
  have hb := upper_bound h0 h1 hr.log
  have hu0 := mark_nonneg h.nonneg S
  have hW := rest_pos S A h0 h1 h
  have hloss := up_loss S A hr h2 h (by omega) hroom hS
    (f := share A (fun k ↦ max (mass m k - 1) 0) (fun k ↦ max (mass m k - 1 - mark S m k) 0))
    (fun _ _ ↦ le_max_right _ _) fun j hj ↦
      drop_four hA hj h S hS.le (le_min zero_le_one (le_max_right _ _)) (min_le_left _ _)
  rw [hA] at hloss ⊢
  norm_num only [Nat.reduceSub] at hloss
  set sh := share A (fun k ↦ max (mass m k - 1) 0) (fun k ↦ max (mass m k - 1 - mark S m k) 0)
  have hd := del_pos h0 3
  have hdr : del r 4 < r := by
    have := (upper_del h2 hb).2.2.2
    linarith
  refine up_poly_lt (Q := (1+r^2)/r * del r 3) (δ := 1/1000) (d' := del r 3) h2 hb hr.log
    (by omega) (fun j _ ↦ hu0 j) hS (fun B _ ↦ hW B) (rest_deletion S A hr h) (del_pos h0 _) hd hdr
    (del_rel h0 3) (by positivity) (by norm_num) (coeff_two_pos hu0 hW hi hk hik ui uk)
    (hloss.trans ?_) (by rw [hA]; exact num_four_margin h2 hb)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set u := mark S m
  have b2 := pair_symm A fun i k ↦ u i * u k * sh i k * rest r G m S A (insert k {i})
  have b3 : ∑ i ∈ A, ∑ k ∈ A.erase i, u i * u k * sh i k * rest r G m S A (insert k {i}) +
      ∑ i ∈ A, ∑ k ∈ A.erase i, u k * u i * sh k i * rest r G m S A (insert i {k}) ≤
      2 * coeff A u (rest r G m S A) 2 := by
    rw [coeff_two, ← sum_add_distrib]
    refine sum_le_sum fun i hi ↦ ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have c1 : sh i k + sh k i ≤ 1 := by
      refine share_add (u := u) hA (fun j ↦ le_max_right _ _) (fun j ↦ ?_) (fun j ↦ ?_)
        (fun j ↦ ?_) hS.le hi hk
      · exact max_le_max (by linarith [hu0 j]) le_rfl
      · exact max_le (by linarith [h.rows j]) zero_le_one
      · exact max_le (by linarith [le_max_left (mass m j - 1 - mark S m j) 0])
          (add_nonneg (le_max_right _ _) (hu0 j))
    have c2 : (insert i {k} : Finset R) = insert k {i} := pair_comm i k
    have c3 : 0 ≤ u i * u k * rest r G m S A (insert k {i}) :=
      mul_nonneg (mul_nonneg (hu0 i) (hu0 k)) (hW _).le
    have := mul_le_mul_of_nonneg_left c1 c3
    rw [c2]
    linarith
  linarith

/-- Three rows, from `r = 1/2` on. -/
theorem spread_three (hr : Range r) (h2 : 1/2 ≤ r) (h : Partial G m)
    (hm : ∀ j ∈ A, mass m j = 2) (hA : #A = 3)
    (hroom : room G m A = 1) (hS : ∑ j ∈ A, mark S m j = 1) {i k : R} (hi : i ∈ A) (hk : k ∈ A)
    (hik : i ≠ k) (ui : 0 < mark S m i) (uk : 0 < mark S m k) :
    ((1-r) + del r #A) * poly A (mark S m) (rest r G m S A) r <
      poly A (mark S m) (rest r G m S A) (-(1-r)) := by
  have h0 := hr.pos
  have h1 := hr.lt_one
  have hb := upper_bound h0 h1 hr.log
  have hu0 := mark_nonneg h.nonneg S
  have hW := rest_pos S A h0 h1 h
  obtain ⟨l, hl⟩ : ∃ l, (A.erase i).erase k = {l} := card_eq_one.mp (by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hik.symm, hk⟩), card_erase_of_mem hi, hA])
  have hlA : l ∈ (A.erase i).erase k := hl ▸ mem_singleton_self l
  have hkl : k ≠ l := (ne_of_mem_erase hlA).symm
  have hil : i ≠ l := (ne_of_mem_erase (mem_of_mem_erase hlA)).symm
  have hAe : A = {i, k, l} := by
    rw [← hl, insert_erase (mem_erase.mpr ⟨hik.symm, hk⟩), insert_erase hi]
  have hg : min 1 (max (spare G m A) 0) = 1 := by
    rw [room, prod_congr rfl fun j hj ↦ by rw [hm j hj]] at hroom
    norm_num only [prod_const_one, mul_one] at hroom
    simpa using hroom
  have hlA' : l ∈ A := mem_of_mem_erase (mem_of_mem_erase hlA)
  have hsum : mark S m i + mark S m k + mark S m l = 1 := by
    rw [← hS, hAe, sum_insert (by simp [hik, hil]), sum_pair hkl, add_assoc]
  have hmi : mass (off S m) i = 2 - mark S m i := by rw [mass_off, hm i hi]
  have hmk : mass (off S m) k = 2 - mark S m k := by rw [mass_off, hm k hk]
  have hml : mass (off S m) l = 2 - mark S m l := by rw [mass_off, hm l hlA']
  subst hAe
  obtain ⟨ei, ek, el, si, sk, sl⟩ := triple_sets hik hil hkl
  have av (j : R) (hj : j ∈ ({i, k, l} : Finset R)) : UpGood L r (({i, k, l} : Finset R).erase j) :=
    up_avoid h2 h1 hr.log (card_pos.mp (by rw [card_erase_of_mem hj, hA]; norm_num))
  have D1 := up_row_three h2 hb hi hkl ei (av i hi) h S hS.le zero_le_one
    (by rw [hmi]; linarith [hu0 k, hu0 l])
  have D2 := up_row_three h2 hb hk hil ek (av k hk) h S hS.le zero_le_one
    (by rw [hmk]; linarith [hu0 i, hu0 l])
  have D3 := up_row_three h2 hb hlA' hik el (av l hlA') h S hS.le zero_le_one
    (by rw [hml]; linarith [hu0 i, hu0 k])
  rw [← rest_single, ← rest_empty, hg, hmi, hmk, hml] at D1 D2 D3
  have single (j : R) : FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) {j} =
      1/r + r*(mass (off S m) j - 1) := by rw [count_single, vac_add h0 h1]
  have W1 : rest r G m S {i, k, l} {k, l} = 1/r + r*(1 - mark S m i) := by
    rw [rest, si, single, hmi]; ring
  have W2 : rest r G m S {i, k, l} {i, l} = 1/r + r*(1 - mark S m k) := by
    rw [rest, sk, single, hmk]; ring
  have W3 : rest r G m S {i, k, l} {i, k} = 1/r + r*(1 - mark S m l) := by
    rw [rest, sl, single, hml]; ring
  have W4 : rest r G m S {i, k, l} {i, k, l} = 1 := by
    rw [rest, sdiff_self]; exact FreeLabel.count_empty
  rw [hA, poly_three hik hil hkl, poly_three hik hil hkl, W1, W2, W3, W4]
  have fin := three_final_lt h2 hb (del_pos h0 3).le (del_three_lt h2 hb) (hu0 i) (hu0 k) (hu0 l)
    hsum (by
      have := mul_nonneg (hu0 k) (hu0 l)
      have := mul_nonneg (hu0 i) (hu0 l)
      have := mul_pos ui uk
      linarith)
  have hrel := del_rel h0 2
  norm_num only [Nat.reduceAdd] at hrel
  have dp := del_pos h0 3
  have hdr : del r 3 < r := by linarith [del_three_lt h2 hb]
  set W := rest r G m S {i, k, l}
  set u1 := mark S m i
  set u2 := mark S m k
  set u3 := mark S m l
  have a1 : ((1-r) + del r 3)*r + (1-r) = (1-((1-r) + del r 3)) * (1/r - r + del r 2) := by
    have hrr : r * (1/r) = 1 := by field_simp
    linear_combination hrel - hrr
  have a3 : (1/r - r + del r 2)*(u1 * W {i} + u2 * W {k} + u3 * W {l}) - W ∅ ≤
      r^3*Y3 (r^4/(1+r^2+r^4)) 1 1 1 u1 u2 u3 := by
    have t1 := mul_le_mul_of_nonneg_left D1 (hu0 i)
    have t2 := mul_le_mul_of_nonneg_left D2 (hu0 k)
    have t3 := mul_le_mul_of_nonneg_left D3 (hu0 l)
    have e : u1 * W ∅ + u2 * W ∅ + u3 * W ∅ = W ∅ := by rw [← add_mul, ← add_mul, hsum, one_mul]
    have ha (x : ℝ) : 2 - x - 1 = 1 - x := by ring
    simp only [ha] at t1 t2 t3
    unfold Y3
    linarith
  have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 1-((1-r) + del r 3) by linarith)
  linear_combination a4 + fin + (u1 * W {i} + u2 * W {k} + u3 * W {l}) * a1

end

/-- **Marks in two rows.** For rows of mass two with full spare capacity and marks of mass one in at
least two rows, the bound is strict, also without the conflicts of the marked labels. -/
theorem spread {r : ℝ} (hr : Range r) (h : Partial G m) (S : Set (Σ r, L r)) {A : Finset R}
    (hm : ∀ j ∈ A, mass m j = 2) (hroom : room G m A = 1) (hS : ∑ j ∈ A, mark S m j = 1) {i k : R}
    (hi : i ∈ A) (hk : k ∈ A) (hik : i ≠ k) (ui : 0 < mark S m i) (uk : 0 < mark S m k) :
    ((1-r) + del r #A) * FreeLabel.count (strip G S) m (vac (r/(1-r)) m) A <
      FreeLabel.count G (off S m) (vac (r/(1-r)) m) A := by
  rw [poly_marked S A hr.pos hr.lt_one, poly_off S A hr.pos hr.lt_one]
  have hsub : ({i, k} : Finset R) ⊆ A := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hi
    · rw [mem_singleton.mp hx]; exact hk
  have hc := card_le_card hsub
  rw [card_pair hik] at hc
  rcases hc.eq_or_lt with hc | hc
  · obtain rfl := eq_of_subset_of_card_le hsub (by rw [card_pair hik, ← hc])
    rw [← hc]
    exact spread_two S hr h hik hroom hS ui uk
  rcases le_total r (1/2) with h2 | h2
  · exact spread_ring S A hr h2 h hm hc hroom hS hi hk hik ui uk
  obtain h3 | h3 | h3 : #A = 3 ∨ #A = 4 ∨ 5 ≤ #A := by omega
  · exact spread_three S A hr h2 h hm h3 hroom hS hi hk hik ui uk
  · exact spread_four S A hr h2 h h3 hroom hS hi hk hik ui uk
  · exact spread_many S A hr h2 h h3 hroom hS hi hk hik ui uk

end Total.Row

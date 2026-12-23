module

public import SoftConflicts.Numbers
public import SoftConflicts.Pieces
public import SoftConflicts.Round

@[expose] public section

/-!
# The bound for links between halves

For a system of links between halves the mean weight satisfies `Recursion`, and its second-order
polynomial is a sum over the rows that depends only on the number of links at each row. So the bound
can be proved for one path or ring after the other.
-/

namespace SoftConflicts

open Finset
open scoped BigOperators Classical

/-- A product of `1 - w i` if at most one `w i` is not zero. -/
theorem prod_one_sub_eq {ι : Type*} (T : Finset ι) (w : ι → ℝ)
    (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → w i * w j = 0) : ∏ i ∈ T, (1 - w i) = 1 - ∑ i ∈ T, w i := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    have h1 : w i * ∑ j ∈ T, w j = 0 := by
      rw [mul_sum]
      exact sum_eq_zero fun j hj => h i (mem_insert_self i T) j (mem_insert_of_mem hj)
        (ne_of_mem_of_not_mem hj hi).symm
    rw [prod_insert hi, sum_insert hi,
      ih fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)]
    linear_combination h1

/-- The number of links at a row. -/
noncomputable def deg {R : Type*} [Fintype R] (link : R → R → Prop) (i : R) : ℕ := #{j | link i j}

/-! ### Mean weight and second order -/

namespace Halves

variable {R V : Type*} [Fintype R] [Fintype V] [Nonempty V] (H : Halves R V)

omit [Fintype R] [Nonempty V] in
theorem ind_mul_ind {i j k : R} (hj : H.link i j) (hk : H.link i k) (h : j ≠ k) (a : V) :
    ind (H.half i j) a * ind (H.half i k) a = 0 := by
  unfold ind
  split_ifs with h1 h2
  · exact absurd h2 (disjoint_left.mp (H.disj i j k hj hk h) h1)
  all_goals simp

theorem recursion [LinearOrder R] {u : ℝ} : Recursion H.link (u / 4) (mean H.c u) := by
  refine ⟨mean_empty, fun v T hv => ?_⟩
  have term : ∀ k ∈ T, 𝔼 x : R → V, u * H.c v k (x v) (x k) * weight H.c u T x =
      if H.link v k then u / 4 * mean H.c u (T.erase k) else 0 := by
    intro k hk
    have hkv : k ≠ v := ne_of_mem_of_not_mem hk hv
    split_ifs with h
    · have h' := H.link_symm v k h
      have cut : ∀ x : R → V, ind (H.half k v) (x k) * weight H.c u T x =
          ind (H.half k v) (x k) * weight H.c u (T.erase k) x := by
        intro x
        by_cases hx : x k ∈ H.half k v
        · conv_lhs => rw [← insert_erase hk]
          rw [weight_insert (c := H.c) H.sys.symm (notMem_erase k T), prod_eq_one, mul_one]
          intro l hl
          have hlv : v ≠ l := (ne_of_mem_of_not_mem (mem_of_mem_erase hl) hv).symm
          change 1 - u * H.c k l (x k) (x l) = 1
          unfold c
          split_ifs with h2
          · rw [ind, ite_eq_right (disjoint_left.mp (H.disj k v l h' h2 hlv) hx)]
            ring
          · ring
        · simp only [ind, hx, ite_false, zero_mul]
      calc _ = 𝔼 x : R → V, u * (ind (H.half v k) (x v) *
            (ind (H.half k v) (x k) * weight H.c u T x)) :=
            expect_congr rfl fun x _ => by rw [c, ite_eq_left h]; ring
        _ = u * (share (H.half v k) * (share (H.half k v) * mean H.c u (T.erase k))) := by
            rw [← mul_expect, expect_split v (fun a x => ind (H.half v k) a *
              (ind (H.half k v) (x k) * weight H.c u T x)) fun a b x => by
                rw [weight_update hv, Function.update_of_ne hkv]]
            simp only [← mul_expect, ← expect_mul, cut]
            have l : 𝔼 x : R → V, ind (H.half k v) (x k) * weight H.c u (T.erase k) x =
                share (H.half k v) * mean H.c u (T.erase k) :=
              H.sys.expect_label (notMem_erase k T) (ind (H.half k v))
            rw [l]
            rfl
        _ = _ := by
            rw [H.share_half h, H.share_half h']
            ring
    · simp only [c, h, ite_false, mul_zero, zero_mul, expect_const_zero]
  calc mean H.c u (insert v T)
      = 𝔼 x : R → V, (weight H.c u T x -
          ∑ k ∈ T, u * H.c v k (x v) (x k) * weight H.c u T x) := by
        refine expect_congr rfl fun x _ => ?_
        rw [weight_insert (c := H.c) H.sys.symm hv, prod_one_sub_eq, mul_sub, mul_one, mul_comm,
          sum_mul]
        · intro j _ k _ h
          unfold c
          split_ifs with h1 h2
          all_goals try simp only [mul_zero, zero_mul]
          linear_combination u ^ 2 * ind (H.half j v) (x j) * ind (H.half k v) (x k) *
            H.ind_mul_ind h1 h2 h (x v)
    _ = _ := by
        rw [expect_sub_distrib, expect_sum_comm, sum_congr rfl term, ← sum_filter, ← mul_sum]
        rfl

omit [Fintype R] in
theorem dens_eq (i j : R) : dens H.c i j = if H.link i j then 1 / 4 else 0 := by
  simp only [dens, H.part_eq]
  split_ifs with h
  · rw [← expect_div]
    change share _ / 2 = _
    rw [H.share_half h]
    norm_num
  · exact expect_const_zero _

/-- The second-order polynomial is a sum over the rows. -/
theorem second_eq_sum (u : ℝ) : second H.c u =
    ∑ i, (-u * deg H.link i / 8 +
      u ^ 2 / 2 * ((deg H.link i : ℝ) / 32 - (deg H.link i : ℝ) ^ 2 / 16)) := by
  have count : ∀ (i : R) (z : ℝ), ∑ j, (if H.link i j then z else 0) = deg H.link i * z := by
    intro i z
    rw [← sum_filter, sum_const, nsmul_eq_mul, deg]
  have sq : ∀ i j a, part H.c i j a ^ 2 = part H.c i j a / 2 := by
    intro i j a
    rw [H.part_eq]
    unfold ind
    split_ifs <;> norm_num
  have h1 : ∀ i j, var (part H.c i j) = if H.link i j then 1 / 16 else 0 := by
    intro i j
    have : (𝔼 a, part H.c i j a) = dens H.c i j := rfl
    simp only [var, sq, ← expect_div, this, H.dens_eq]
    split_ifs <;> norm_num
  have h2 : ∀ i, var (load H.c i) = (deg H.link i : ℝ) / 8 - (deg H.link i : ℝ) ^ 2 / 16 := by
    intro i
    have e : 𝔼 a, load H.c i a = deg H.link i / 4 := by
      simp only [load]
      rw [expect_sum_comm]
      change ∑ j, dens H.c i j = _
      simp only [H.dens_eq, count]
      ring
    have e2 : ∀ a, load H.c i a ^ 2 = load H.c i a / 2 := by
      intro a
      rw [load, pow_two, sum_mul_sum, sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_eq_single j, ← pow_two, sq]
      · intro k _ hk
        rw [H.part_eq, H.part_eq]
        split_ifs with h3 h4
        all_goals try simp only [mul_zero, zero_mul]
        linear_combination H.ind_mul_ind h3 h4 hk.symm a / 4
      · simp
    simp only [var, e2, ← expect_div, e]
    ring
  have h3 : ∀ i j, dens H.c i j ^ 2 = if H.link i j then 1 / 16 else 0 := by
    intro i j
    rw [H.dens_eq]
    split_ifs <;> norm_num
  simp only [second, h1, h2, h3]
  simp only [H.dens_eq, count]
  rw [← sum_sub_distrib, sum_div, sum_div, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

end Halves

/-! ### One path or ring after the other -/

section
variable {R : Type*} [Fintype R] [DecidableEq R] {link : R → R → Prop} {u : ℝ}

/-- The factor of a row with `k` links in the lower bound. -/
noncomputable def rowValue (u : ℝ) (k : ℕ) : ℝ :=
  Real.exp (third u + (-u * k / 8 + u ^ 2 / 2 * ((k : ℝ) / 32 - (k : ℝ) ^ 2 / 16)))

theorem rowValue_pos (k : ℕ) : 0 < rowValue u k := Real.exp_pos _

theorem rowValue_zero : rowValue u 0 = Real.exp (third u) := by simp [rowValue]

theorem rowValue_two : rowValue u 2 = big u := by
  rw [rowValue, ← Real.exp_log (big_pos u), third]
  congr 1
  push_cast
  ring

theorem rowValue_one_sq : rowValue u 1 ^ 2 = big u ^ 2 * Real.exp (u / 4 + 5 * u ^ 2 / 32) := by
  have h : big u ^ 2 = Real.exp (2 * Real.log (big u)) := by
    rw [two_mul, Real.exp_add, Real.exp_log (big_pos u), pow_two]
  rw [rowValue, h, ← Real.exp_natCast_mul, ← Real.exp_add, third]
  congr 1
  push_cast
  ring

/-- Two different neighbours. -/
theorem deg_eq_two (hd : ∀ r, deg link r ≤ 2) {r s t : R} (hs : link r s) (ht : link r t)
    (h : s ≠ t) : deg link r = 2 := by
  refine le_antisymm (hd r) ?_
  rw [← card_pair h]
  refine card_le_card fun x hx => ?_
  rcases mem_insert.mp hx with rfl | hx
  · simpa using hs
  · rw [mem_singleton.mp hx]
    simpa using ht

theorem deg_ring (hd : ∀ r, deg link r ≤ 2) {m : ℕ} (hm : 3 ≤ m) {g : ℕ → R}
    (hg : Piece link (RingNext m) m g) : ∀ i < m, deg link (g i) = 2 := by
  intro i hi
  have h1 : link (g i) (g (if i + 1 < m then i + 1 else 0)) := (hg.iff i hi _).mpr
    ⟨_, by split_ifs <;> omega, rfl, by unfold RingNext Next; split_ifs <;> omega⟩
  have h2 : link (g i) (g (if i = 0 then m - 1 else i - 1)) := (hg.iff i hi _).mpr
    ⟨_, by split_ifs <;> omega, rfl, by unfold RingNext Next; split_ifs <;> omega⟩
  refine deg_eq_two hd h1 h2 fun e => ?_
  have := hg.inj _ (by split_ifs <;> omega) _ (by split_ifs <;> omega) e
  split_ifs at this <;> omega

theorem deg_path_inner (hd : ∀ r, deg link r ≤ 2) {m : ℕ} {g : ℕ → R} (hg : Piece link Next m g) :
    ∀ i, i + 2 < m → deg link (g (i + 1)) = 2 := by
  intro i hi
  have h1 : link (g (i + 1)) (g i) := (hg.iff _ (by omega) _).mpr ⟨i, by omega, rfl, .inr rfl⟩
  have h2 : link (g (i + 1)) (g (i + 2)) :=
    (hg.iff _ (by omega) _).mpr ⟨i + 2, by omega, rfl, .inl rfl⟩
  refine deg_eq_two hd h1 h2 fun e => ?_
  have := hg.inj _ (by omega) _ (by omega) e
  omega

omit [DecidableEq R] in
theorem deg_path_end {m : ℕ} {g : ℕ → R} (hg : Piece link Next (m + 2) g) :
    deg link (g 0) = 1 ∧ deg link (g (m + 1)) = 1 := by
  constructor
  · refine card_eq_one.mpr ⟨g 1, ?_⟩
    ext s
    rw [mem_filter, mem_singleton, hg.iff 0 (by omega)]
    constructor
    · rintro ⟨-, j, hj, rfl, h⟩
      unfold Next at h
      rw [show j = 1 by omega]
    · rintro rfl
      exact ⟨mem_univ _, 1, by omega, rfl, .inl rfl⟩
  · refine card_eq_one.mpr ⟨g m, ?_⟩
    ext s
    rw [mem_filter, mem_singleton, hg.iff (m + 1) (by omega)]
    constructor
    · rintro ⟨-, j, hj, rfl, h⟩
      unfold Next at h
      rw [show j = m by omega]
    · rintro rfl
      exact ⟨mem_univ _, m, by omega, rfl, .inr rfl⟩

omit [Fintype R] in
theorem prod_image_piece {N : ℕ → ℕ → Prop} {m : ℕ} {g : ℕ → R} (hg : Piece link N m g)
    (y : R → ℝ) : ∏ r ∈ (range m).image g, y r = ∏ i ∈ range m, y (g i) :=
  prod_image fun i hi j hj h => hg.inj i (by simpa using hi) j (by simpa using hj) h

/-- The value of a path is at least the product of the row values, with a small gain. -/
theorem path_bound (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) (hd : ∀ r, deg link r ≤ 2) {m : ℕ} {g : ℕ → R}
    (hg : Piece link Next m g) :
    (1 + ratio u ^ 3) * ∏ i ∈ range m, rowValue u (deg link (g i)) ≤ pathValue (u / 4) m := by
  rcases m with - | - | m
  · exact absurd hg.pos (lt_irrefl 0)
  · have h : deg link (g 0) = 0 := by
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun s _ h => ?_)
      obtain ⟨j, hj, -, h⟩ := (hg.iff 0 one_pos s).mp h
      unfold Next at h
      omega
    rw [prod_range_one, h, rowValue_zero, mul_comm]
    exact one_row_bound h0 h1
  · have hs : 0 < √(1 - u) := by linarith [le_sqrt_one_sub h1]
    have hb := big_pos u
    have hr0 := ratio_nonneg h0
    have hr1 := ratio_le_one h0 h1
    have e : pathValue (u / 4) (m + 2) =
        big u ^ (m + 2) * (big u / √(1 - u) * (1 - ratio u ^ (m + 3))) := by
      have h := pathValue_eq (big_add_small u) (m + 2)
      rw [big_sub_small, big_mul_small (by linarith)] at h
      rw [← mul_left_inj' hs.ne', h, ratio, div_pow]
      field_simp
      ring
    have ends := deg_path_end hg
    rw [prod_range_succ, prod_range_succ', prod_congr rfl fun i hi =>
      by rw [deg_path_inner hd hg i (by have := mem_range.mp hi; omega)], prod_const, card_range,
      ends.1, ends.2, rowValue_two, e]
    calc _ = big u ^ m * rowValue u 1 ^ 2 * (1 + ratio u ^ 3) := by ring
      _ = big u ^ (m + 2) * (Real.exp (u / 4 + 5 * u ^ 2 / 32) * (1 + ratio u ^ 3)) := by
          rw [rowValue_one_sq]; ring
      _ ≤ big u ^ (m + 2) * (big u / √(1 - u) * (1 - ratio u ^ 3)) := by
          exact mul_le_mul_of_nonneg_left (ends_bound h0 h1) (by positivity)
      _ ≤ _ := by
          have := pow_le_pow_of_le_one hr0 hr1 (show 3 ≤ m + 3 by omega)
          gcongr

/-- The value of a ring. -/
theorem ring_value (h1 : u ≤ 1 / 100) (m : ℕ) :
    pathValue (u / 4) (m + 3) - u / 4 * pathValue (u / 4) (m + 1) =
      big u ^ (m + 3) * (1 + ratio u ^ (m + 3)) := by
  have hs : 0 < √(1 - u) := by linarith [le_sqrt_one_sub h1]
  have h := ringValue_eq (big_add_small u) (by rw [big_sub_small]; exact hs.ne') (m + 1)
  rw [big_mul_small (by linarith)] at h
  have hb := (big_pos u).ne'
  rw [h, ratio, div_pow]
  field_simp

variable {f : Finset R → ℝ}

theorem mul_one_add_pow_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {a b n : ℕ} (h : a ≤ n) :
    1 + r ^ n + r ^ b ≤ (1 + r ^ a) * (1 + r ^ b) := by
  have := pow_le_pow_of_le_one h0 h1 h
  have := mul_nonneg (pow_nonneg h0 a) (pow_nonneg h0 b)
  nlinarith

/-- The lower bound for every set of rows that is closed under links. -/
theorem lower_bound (hf : Recursion link (u / 4) f) (hs : ∀ r s, link r s → link s r)
    (hi : ∀ r, ¬link r r) (hd : ∀ r, deg link r ≤ 2) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100)
    (S : Finset R) : S.Nonempty → (∀ r ∈ S, ∀ s, link r s → s ∈ S) →
      (1 + ratio u ^ max #S 3) * ∏ r ∈ S, rowValue u (deg link r) ≤ f S := by
  induction S using Finset.strongInduction with
  | _ S ih =>
  intro hS hc
  have hr0 := ratio_nonneg h0
  have hr1 := ratio_le_one h0 h1
  obtain ⟨m, g, hgS, hg⟩ := exists_piece hs hi hd hS hc
  set C := (range m).image g with hC
  have hCS : C ⊆ S := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    exact hgS i (mem_range.mp hi)
  -- the value of the component
  obtain ⟨k, x, hk, hx, hfx, hm⟩ : ∃ (k : ℕ) (x : ℝ), k ≤ max #S 3 ∧
      (1 + ratio u ^ k) * ∏ r ∈ C, rowValue u (deg link r) ≤ x ∧ f S = x * f (S \ C) ∧ 0 < m := by
    have cardC : ∀ {N : ℕ → ℕ → Prop}, Piece link N m g → m ≤ #S := fun h => by
      rw [← card_range m, ← card_image_of_injOn (s := range m) (f := g) fun i hi j hj e =>
        h.inj i (by simpa using hi) j (by simpa using hj) e]
      exact card_le_card hCS
    rcases hg with ⟨h3, hg⟩ | hg
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h3
      refine ⟨m + 3, _, (cardC hg).trans (le_max_left _ _), ?_, hf.ring hg hgS, hg.pos⟩
      rw [prod_image_piece hg, prod_congr rfl fun i hi => by
        rw [deg_ring hd h3 hg i (mem_range.mp hi)], prod_const, card_range, rowValue_two,
        ring_value h1, mul_comm]
    · refine ⟨3, _, le_max_right _ _, ?_, hf.path g m S hg.inj hgS fun i hi s _ => hg.iff i hi s,
        hg.pos⟩
      rw [prod_image_piece hg]
      exact path_bound h0 h1 hd hg
  have hCne : C.Nonempty := (nonempty_range_iff.mpr hm.ne').image g
  have hpC : 0 < ∏ r ∈ C, rowValue u (deg link r) := prod_pos fun _ _ => rowValue_pos _
  rw [hfx, ← prod_sdiff hCS]
  rcases (S \ C).eq_empty_or_nonempty with hE | hE
  · rw [hE, prod_empty, one_mul, hf.empty, mul_one]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hpC.le) hx
    linarith [pow_le_pow_of_le_one hr0 hr1 hk]
  · have closed : ∀ r ∈ S \ C, ∀ s, link r s → s ∈ S \ C := by
      intro r hr s hl
      obtain ⟨hrS, hrC⟩ := mem_sdiff.mp hr
      refine mem_sdiff.mpr ⟨hc r hrS s hl, fun hsC => hrC ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hsC
      rcases hg with ⟨-, hg⟩ | hg
      all_goals
        obtain ⟨j, hj, rfl, -⟩ := (hg.iff i (mem_range.mp hi) r).mp (hs _ _ hl)
        exact mem_image_of_mem g (mem_range.mpr hj)
    have h2 := ih _ (sdiff_ssubset hCS hCne) hE closed
    have hpE : 0 < ∏ r ∈ S \ C, rowValue u (deg link r) := prod_pos fun _ _ => rowValue_pos _
    refine le_trans ?_ (mul_le_mul hx h2 (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans hx))
    calc _ ≤ ((1 + ratio u ^ k) * (1 + ratio u ^ max #(S \ C) 3)) *
          ((∏ r ∈ S \ C, rowValue u (deg link r)) * ∏ r ∈ C, rowValue u (deg link r)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := mul_one_add_pow_le hr0 hr1 hk (b := max #(S \ C) 3)
          have := pow_nonneg hr0 (max #(S \ C) 3)
          linarith
      _ = _ := by ring

omit [DecidableEq R] in
/-- If every row has two links, some rows form a ring. -/
theorem exists_ring_piece (hs : ∀ r s, link r s → link s r) (hi : ∀ r, ¬link r r)
    (hd : ∀ r, deg link r = 2) [Nonempty R] :
    ∃ (m : ℕ) (g : ℕ → R), 3 ≤ m ∧ Piece link (RingNext m) m g := by
  obtain ⟨m, g, -, hg⟩ := exists_piece hs hi (fun r => (hd r).le) univ_nonempty
    fun _ _ s _ => mem_univ s
  refine ⟨m, g, hg.resolve_right fun hg => ?_⟩
  rcases m with - | - | m
  · exact absurd hg.pos (lt_irrefl 0)
  · have h2 : 0 < deg link (g 0) := by rw [hd]; exact two_pos
    obtain ⟨s, hs⟩ := card_pos.mp h2
    obtain ⟨j, hj, -, h⟩ := (hg.iff 0 one_pos s).mp (mem_filter.mp hs).2
    unfold Next at h
    omega
  · have h2 := hd (g 0)
    rw [(deg_path_end hg).1] at h2
    omega

/-- If every row has two links and the value is that of one ring, the rows form one ring. -/
theorem exists_ring (hf : Recursion link (u / 4) f) (hs : ∀ r s, link r s → link s r)
    (hi : ∀ r, ¬link r r) (hd : ∀ r, deg link r = 2) [Nonempty R] (h0 : 0 < u) (h1 : u ≤ 1 / 100)
    (h : f univ ≤ big u ^ Fintype.card R * (1 + ratio u ^ Fintype.card R)) :
    ∃ g : ℕ → R, Piece link (RingNext (Fintype.card R)) (Fintype.card R) g := by
  have hd' : ∀ r, deg link r ≤ 2 := fun r => (hd r).le
  have hr0 := ratio_nonneg h0.le
  have hr1 := ratio_le_one h0.le h1
  obtain ⟨m, g, h3, hg⟩ := exists_ring_piece hs hi hd
  have hc : #((range m).image g) = m := by
    rw [card_image_of_injOn fun i hi j hj e =>
      hg.inj i (by simpa using hi) j (by simpa using hj) e, card_range]
  have hu : (range m).image g = univ := by
    by_contra hne
    have hE : (univ \ (range m).image g).Nonempty :=
      sdiff_nonempty.mpr fun h => hne (univ_subset_iff.mp h)
    have hcE : #(univ \ (range m).image g) + m = Fintype.card R := by
      have := card_sdiff_add_card_eq_card (subset_univ ((range m).image g))
      rwa [hc, card_univ] at this
    have h2 := lower_bound hf hs hi hd' h0.le h1 (univ \ (range m).image g) hE fun r hr s hl => by
      refine mem_sdiff.mpr ⟨mem_univ s, fun hsC => (mem_sdiff.mp hr).2 ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hsC
      obtain ⟨j, hj, rfl, -⟩ := (hg.iff i (mem_range.mp hi) r).mp (hs _ _ hl)
      exact mem_image_of_mem g (mem_range.mpr hj)
    simp only [hd, prod_const, rowValue_two] at h2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h3
    rw [hf.ring hg fun i _ => mem_univ _, ring_value h1] at h
    have hb := big_pos u
    have h4 := mul_one_add_pow_le hr0 hr1 (show m + 3 ≤ Fintype.card R by omega)
      (b := max #(univ \ (range (m + 3)).image g) 3)
    have h5 : 0 < ratio u ^ max #(univ \ (range (m + 3)).image g) 3 := pow_pos (ratio_pos h0) _
    have h6 : (0 : ℝ) ≤ big u ^ (m + 3) * (1 + ratio u ^ (m + 3)) := by positivity
    have h7 := (mul_le_mul_of_nonneg_left h2 h6).trans h
    have e : big u ^ Fintype.card R =
        big u ^ #(univ \ (range (m + 3)).image g) * big u ^ (m + 3) := by rw [← hcE, pow_add]
    rw [e] at h7
    have h8 : big u ^ (m + 3) * (1 + ratio u ^ (m + 3)) *
        ((1 + ratio u ^ max #(univ \ (range (m + 3)).image g) 3) *
          big u ^ #(univ \ (range (m + 3)).image g)) =
        big u ^ #(univ \ (range (m + 3)).image g) * big u ^ (m + 3) * ((1 + ratio u ^ (m + 3)) *
          (1 + ratio u ^ max #(univ \ (range (m + 3)).image g) 3)) := by ring
    rw [h8] at h7
    have h9 := le_of_mul_le_mul_left h7 (by positivity)
    linarith
  have hmn : m = Fintype.card R := by rw [← hc, hu, card_univ]
  subst hmn
  exact ⟨g, hg⟩

end

end SoftConflicts

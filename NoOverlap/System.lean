module

public import NoOverlap.Merge

@[expose] public section

/-!
# The count of a system

Rows of mass `2 - a i` with private mass at least `a i`, and resources such that, seen from each
slot, the other slots of its resource have mass at most `1`. With `D = ∑ a i`, the count is at least
`1` (`one_le_cnt`), and at least `2 - D` if `D ≤ 1` (`two_sub_le_cnt`).

The second bound is proved by induction on the rows and then on the slots. If a resource with two
slots has a slot of mass one, two rows are merged. If a row has two slots in such resources, mass is
moved between them. Otherwise the lower bound of `LowerBound` is enough for five rows, and three or
four rows are merged into two.
-/

noncomputable section
open Classical Finset
namespace NoOverlap

variable {ι κ : Type*} [Fintype κ]

/-- The conditions on a system. -/
structure Sys (S : Finset ι) (x : ι → κ → ℝ) (r a : ι → ℝ) : Prop where
  slot : ∀ i j, 0 ≤ x i j
  deficit : ∀ i, 0 ≤ a i
  private_ge : ∀ i, a i ≤ r i
  row : ∀ i ∈ S, r i + ∑ j, x i j = 2 - a i
  col : ∀ j, ∀ i ∈ S, 0 < x i j → ∑ k ∈ S, x k j ≤ 1 + x i j

variable {S : Finset ι} {x : ι → κ → ℝ} {r a : ι → ℝ}

namespace Sys

theorem r_nonneg (h : Sys S x r a) (i : ι) : 0 ≤ r i := (h.deficit i).trans (h.private_ge i)

theorem le_two (h : Sys S x r a) {i : ι} (hi : i ∈ S) (j : κ) : x i j ≤ 2 := by
  have h1 := single_le_sum (f := fun j => x i j) (fun j _ => h.slot i j) (mem_univ j)
  have := h.row i hi; have := h.r_nonneg i; have := h.deficit i
  linarith

/-- Two slots of the same resource. -/
theorem le_one (h : Sys S x r a) {i k : ι} (hi : i ∈ S) (hk : k ∈ S) (hik : i ≠ k) {j : κ}
    (hkj : 0 < x k j) : x i j ≤ 1 := by
  have h1 := h.col j k hk hkj
  have h2 := sum_le_sum_of_subset_of_nonneg (f := fun l => x l j)
    (insert_subset hi (singleton_subset_iff.mpr hk)) fun l _ _ => h.slot l j
  rw [sum_pair hik] at h2
  linarith

theorem col_le_two (h : Sys S x r a) (j : κ) : ∑ i ∈ S, x i j ≤ 2 := by
  by_cases h0 : ∃ i ∈ S, 0 < x i j
  · obtain ⟨i, hi, hij⟩ := h0
    by_cases h1 : ∃ k ∈ S, k ≠ i ∧ 0 < x k j
    · obtain ⟨k, hk, hki, hkj⟩ := h1
      have := h.col j i hi hij
      have := h.le_one hi hk hki.symm hkj
      linarith
    · push Not at h1
      rw [sum_eq_single_of_mem i hi fun k hk hki => le_antisymm (h1 k hk hki) (h.slot k j)]
      exact h.le_two hi j
  · push Not at h0
    rw [sum_eq_zero fun i hi => le_antisymm (h0 i hi) (h.slot i j)]
    norm_num

end Sys

/-- The rows with a slot in resource `j`. -/
def ends (S : Finset ι) (x : ι → κ → ℝ) (j : κ) : Finset ι := S.filter fun i => 0 < x i j

omit [Fintype κ] in
theorem mem_ends {i : ι} {j : κ} : i ∈ ends S x j ↔ i ∈ S ∧ 0 < x i j := mem_filter

/-- The gain of resource `j`. -/
def gn (S : Finset ι) (x : ι → κ → ℝ) (j : κ) : ℝ := gain S fun i => x i j / 2

namespace Sys

omit [Fintype κ] in
theorem filter_half (S : Finset ι) (x : ι → κ → ℝ) (j : κ) :
    (S.filter fun i => 0 < x i j / 2) = ends S x j :=
  filter_congr fun i _ => by constructor <;> intro h <;> linarith

theorem gn_ge (h : Sys S x r a) {j : κ} (hj : (ends S x j).card ≠ 2) :
    0.14 * ∑ i ∈ S, x i j ≤ gn S x j := by
  have := gain_ge (S := S) (p := fun i => x i j / 2) (fun i _ => by have := h.slot i j; linarith)
    (fun i hi hp => by
      have := h.col j i hi (by linarith)
      rw [← sum_div]
      linarith) (by rwa [filter_half])
  rw [← sum_div] at this
  unfold gn
  linarith

theorem gn_two (h : Sys S x r a) {j : κ} {i k : ι} (hik : i ≠ k) (hj : ends S x j = {i, k}) :
    0 ≤ gn S x j ∧ (1 ≤ x i j + x k j → (2 - (x i j + x k j)) / 4 ≤ gn S x j) := by
  have hi : i ∈ S ∧ 0 < x i j := mem_ends.mp (hj ▸ mem_insert_self i _)
  have hk : k ∈ S ∧ 0 < x k j := mem_ends.mp (hj ▸ mem_insert_of_mem (mem_singleton_self k))
  have h1 := h.le_one hi.1 hk.1 hik hk.2
  have h2 := h.le_one hk.1 hi.1 hik.symm hi.2
  have := gain_two (S := S) (p := fun i => x i j / 2) (fun i _ => by have := h.slot i j; linarith)
    hik (by rw [filter_half, hj]) (by linarith)
  refine ⟨this.1, fun h3 => ?_⟩
  have := this.2 (by linarith)
  unfold gn
  linarith

theorem gn_nonneg (h : Sys S x r a) (j : κ) : 0 ≤ gn S x j := by
  by_cases hj : (ends S x j).card = 2
  · obtain ⟨i, k, hik, e⟩ := card_eq_two.mp hj
    exact (h.gn_two hik e).1
  · exact (mul_nonneg (by norm_num) (sum_nonneg fun i _ => h.slot i j)).trans (h.gn_ge hj)

variable [Fintype ι]

theorem exp_le (h : Sys S x r a) :
    Real.exp (∑ j, gn S x j + ∑ i ∈ S, (r i - a i) / 2 * Real.log 2) ≤ cnt x r S univ :=
  lower_bound h.slot h.deficit h.private_ge h.row h.col_le_two

theorem one_le_cnt (h : Sys S x r a) : 1 ≤ cnt x r S univ := by
  refine le_trans (Real.one_le_exp (add_nonneg (sum_nonneg fun j _ => h.gn_nonneg j)
    (sum_nonneg fun i _ => ?_))) h.exp_le
  have := h.private_ge i
  have := log_two_bounds
  exact mul_nonneg (by linarith) (by linarith)

end Sys

/-! ## Merging and moving mass -/

/-- The condition on a resource survives merging, for any slot at most the sum of the old two. -/
theorem merged_col {i k : ι} (hi : i ∈ S) (hk : k ∈ S) (hik : i ≠ k) {f : ι → ℝ} (f0 : ∀ p, 0 ≤ f p)
    (hf : ∀ p ∈ S, 0 < f p → ∑ q ∈ S, f q ≤ 1 + f p) {t : ℝ} (ht : t ≤ f i + f k) :
    ∀ p ∈ S.erase i, 0 < Function.update f k t p →
      ∑ q ∈ S.erase i, Function.update f k t q ≤ 1 + Function.update f k t p := by
  have hk' : k ∈ S.erase i := mem_erase.mpr ⟨hik.symm, hk⟩
  have e1 : ∑ q ∈ S.erase i, Function.update f k t q = t + ∑ q ∈ (S.erase i).erase k, f q := by
    rw [← add_sum_erase _ _ hk', Function.update_self]
    congr 1
    exact sum_congr rfl fun q hq => Function.update_of_ne (ne_of_mem_erase hq) _ _
  have e2 : ∑ q ∈ S, f q = f i + (f k + ∑ q ∈ (S.erase i).erase k, f q) := by
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hk']
  intro p hp hpos
  rw [e1]
  by_cases hpk : p = k
  · subst hpk
    rw [Function.update_self] at hpos ⊢
    have i0 := f0 i
    have k0 := f0 p
    rcases i0.eq_or_lt with h | h
    · have := hf p hk (by linarith)
      linarith
    · have := hf i hi h
      linarith
  · rw [Function.update_of_ne hpk] at hpos ⊢
    have := hf p (mem_of_mem_erase hp) hpos
    linarith

omit [Fintype κ] in
theorem update_apply_col (x : ι → κ → ℝ) (k : ι) (v : κ → ℝ) (j : κ) (p : ι) :
    Function.update x k v p j = Function.update (fun q => x q j) k (v j) p := by
  by_cases h : p = k
  · subst h; simp
  · simp [h]

omit [Fintype κ] in
/-- The other rows have no slot in a resource with two slots. -/
theorem eq_zero_of_ends (h : ∀ i j, 0 ≤ x i j) {i k : ι} {j : κ} (hj : ends S x j = {i, k}) :
    ∀ l ∈ S, l ≠ i → l ≠ k → x l j = 0 := by
  intro l hl hi hk
  by_contra hne
  have : l ∈ ends S x j := mem_ends.mpr ⟨hl, (h l j).lt_of_ne' hne⟩
  rw [hj, mem_insert, mem_singleton] at this
  exact this.elim hi hk

/-- **Merging along a slot of mass one.** -/
theorem Sys.merge_one (h : Sys S x r a) {i k : ι} {j : κ} (hik : i ≠ k) (hj : ends S x j = {i, k})
    (h1 : x i j = 1) :
    ∃ (x' : ι → κ → ℝ) (r' a' : ι → ℝ), Sys (S.erase i) x' r' a' ∧
      ∑ l ∈ S.erase i, a' l ≤ ∑ l ∈ S, a l ∧ cnt x' r' (S.erase i) univ ≤ cnt x r S univ := by
  have hi : i ∈ S ∧ 0 < x i j := mem_ends.mp (hj ▸ mem_insert_self i _)
  have hk : k ∈ S ∧ 0 < x k j := mem_ends.mp (hj ▸ mem_insert_of_mem (mem_singleton_self k))
  have hk' : k ∈ S.erase i := mem_erase.mpr ⟨hik.symm, hk.1⟩
  have hb : x k j ≤ 1 := h.le_one hk.1 hi.1 hik.symm hi.2
  refine ⟨Function.update x k (lightRow x i k j), Function.update r k (x i j * r k + x k j * r i),
    Function.update a k (a k + x k j * a i), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_,
    merge_light hi.1 hk.1 hik h.slot h.r_nonneg (eq_zero_of_ends h.slot hj)⟩
  · intro p l
    by_cases hp : p = k
    · subst hp
      rw [Function.update_self]
      exact lightRow_nonneg h.slot _ _ _ _
    · rw [Function.update_of_ne hp]
      exact h.slot p l
  · intro p
    by_cases hp : p = k
    · subst hp
      rw [Function.update_self]
      exact add_nonneg (h.deficit _) (mul_nonneg hk.2.le (h.deficit _))
    · rw [Function.update_of_ne hp]
      exact h.deficit p
  · intro p
    by_cases hp : p = k
    · subst hp
      rw [Function.update_self, Function.update_self, h1, one_mul]
      exact add_le_add (h.private_ge _) (mul_le_mul_of_nonneg_left (h.private_ge _) hk.2.le)
    · rw [Function.update_of_ne hp, Function.update_of_ne hp]
      exact h.private_ge p
  · intro p hp
    by_cases hpk : p = k
    · subst hpk
      simp only [Function.update_self]
      rw [sum_lightRow, h1]
      have e1 := h.row i hi.1
      have e2 := h.row p hk.1
      linear_combination e2 + x p j * e1
    · simp only [Function.update_of_ne hpk]
      exact h.row p (mem_of_mem_erase hp)
  · intro l
    simp only [update_apply_col]
    refine merged_col hi.1 hk.1 hik (fun p => h.slot p l) (h.col l) ?_
    unfold lightRow
    split_ifs
    · exact add_nonneg (h.slot _ _) (h.slot _ _)
    · rw [h1]
      nlinarith [h.slot i l]
  · rw [← add_sum_erase _ _ hk', Function.update_self, ← add_sum_erase S a hi.1,
      ← add_sum_erase _ a hk',
      sum_congr rfl fun l hl => Function.update_of_ne (ne_of_mem_erase hl) _ _]
    nlinarith [h.deficit i]

/-- Row `i` after moving the mass `t` from resource `j'` to resource `j`. -/
def shift (x : ι → κ → ℝ) (i : ι) (j j' : κ) (t : ℝ) (l : κ) : ℝ :=
  x i l + (if l = j then t else 0) - if l = j' then t else 0

theorem sum_shift (i : ι) (j j' : κ) (t : ℝ) (g : κ → ℝ) :
    ∑ l, shift x i j j' t l * g l = ∑ l, x i l * g l + t * (g j - g j') := by
  simp only [shift, sub_mul, add_mul, ite_mul, zero_mul, sum_sub_distrib, sum_add_distrib,
    sum_ite_eq', mem_univ, ite_true]
  ring

/-- A resource with at most two slots, both of mass at most one. -/
theorem pair_col {f : ι → ℝ} {i k : ι} (hi : i ∈ S) (hk : k ∈ S) (hik : i ≠ k)
    (h0 : ∀ l ∈ S, l ≠ i → l ≠ k → f l = 0) (h1 : f i ≤ 1) (h2 : f k ≤ 1) :
    ∀ p ∈ S, 0 < f p → ∑ q ∈ S, f q ≤ 1 + f p := by
  intro p hp hpos
  have e : ∑ q ∈ S, f q = f i + f k := by
    rw [← sum_pair hik]
    refine (sum_subset (insert_subset hi (singleton_subset_iff.mpr hk)) fun l hl hl' => ?_).symm
    rw [mem_insert, mem_singleton, not_or] at hl'
    exact h0 l hl hl'.1 hl'.2
  rw [e]
  by_cases hpi : p = i
  · subst hpi; linarith
  by_cases hpk : p = k
  · subst hpk; linarith
  · exact absurd (h0 p hp hpi hpk) hpos.ne'

/-- **Moving mass between two resources with two slots.** -/
theorem Sys.move (h : Sys S x r a) {i k k' : ι} {j j' : κ} (hjj : j ≠ j') (hik : i ≠ k)
    (hik' : i ≠ k') (hj : ends S x j = {i, k}) (hj' : ends S x j' = {i, k'}) {t : ℝ} (t0 : 0 ≤ t)
    (t1 : t ≤ 1 - x i j) (t2 : t ≤ x i j')
    (hM : cnt x r (S.erase i) (univ.erase j) ≤ cnt x r (S.erase i) (univ.erase j')) :
    Sys S (Function.update x i (shift x i j j' t)) r a ∧
      cnt (Function.update x i (shift x i j j' t)) r S univ ≤ cnt x r S univ := by
  have hi : i ∈ S ∧ 0 < x i j := mem_ends.mp (hj ▸ mem_insert_self i _)
  have hk : k ∈ S ∧ 0 < x k j := mem_ends.mp (hj ▸ mem_insert_of_mem (mem_singleton_self k))
  have hk' : k' ∈ S ∧ 0 < x k' j' :=
    mem_ends.mp (hj' ▸ mem_insert_of_mem (mem_singleton_self k'))
  have hi' : i ∈ S ∧ 0 < x i j' := mem_ends.mp (hj' ▸ mem_insert_self i _)
  have vj : shift x i j j' t j = x i j + t := by simp [shift, hjj]
  have vj' : shift x i j j' t j' = x i j' - t := by simp [shift, hjj.symm]
  have vl : ∀ l, l ≠ j → l ≠ j' → shift x i j j' t l = x i l := fun l h1 h2 => by
    simp [shift, h1, h2]
  have v0 : ∀ l, 0 ≤ shift x i j j' t l := by
    intro l
    by_cases h1 : l = j
    · subst h1; rw [vj]; linarith [hi.2]
    by_cases h2 : l = j'
    · subst h2; rw [vj']; linarith
    · rw [vl l h1 h2]; exact h.slot i l
  have slot : ∀ p l, 0 ≤ Function.update x i (shift x i j j' t) p l := by
    intro p l
    by_cases hp : p = i
    · subst hp; rw [Function.update_self]; exact v0 l
    · rw [Function.update_of_ne hp]; exact h.slot p l
  refine ⟨⟨slot, h.deficit, h.private_ge, ?_, ?_⟩, ?_⟩
  · intro p hp
    by_cases hpi : p = i
    · subst hpi
      have := sum_shift (x := x) p j j' t fun _ => 1
      simp only [mul_one, sub_self, mul_zero, add_zero] at this
      rw [Function.update_self, this]
      exact h.row p hp
    · rw [Function.update_of_ne hpi]
      exact h.row p hp
  · intro l
    by_cases h1 : l = j
    · subst h1
      refine pair_col hi.1 hk.1 hik (fun q hq q1 q2 => ?_) ?_ ?_
      · rw [Function.update_of_ne q1]
        exact eq_zero_of_ends h.slot hj q hq q1 q2
      · rw [Function.update_self, vj]; linarith
      · rw [Function.update_of_ne hik.symm]
        exact h.le_one hk.1 hi.1 hik.symm hi.2
    by_cases h2 : l = j'
    · subst h2
      refine pair_col hi.1 hk'.1 hik' (fun q hq q1 q2 => ?_) ?_ ?_
      · rw [Function.update_of_ne q1]
        exact eq_zero_of_ends h.slot hj' q hq q1 q2
      · rw [Function.update_self, vj']
        linarith [h.le_one hi.1 hk'.1 hik' hk'.2]
      · rw [Function.update_of_ne hik'.symm]
        exact h.le_one hk'.1 hi.1 hik'.symm hi'.2
    · have e : ∀ p, Function.update x i (shift x i j j' t) p l = x p l := by
        intro p
        by_cases hp : p = i
        · subst hp; rw [Function.update_self, vl l h1 h2]
        · rw [Function.update_of_ne hp]
      simp only [e]
      exact h.col l
  · have e : ∀ T, cnt (Function.update x i (shift x i j j' t)) r (S.erase i) T =
        cnt x r (S.erase i) T := fun T =>
      cnt_congr _ _ (fun l hl _ _ => by rw [Function.update_of_ne (ne_of_mem_erase hl)])
        fun _ _ => rfl
    rw [cnt_row hi.1, cnt_row hi.1]
    simp only [Function.update_self, e]
    rw [sum_shift i j j' t fun l => cnt x r (S.erase i) (univ.erase l)]
    have := mul_nonneg t0 (sub_nonneg.mpr hM)
    linarith

/-! ## Three or four rows -/

theorem conflict_le {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : X + 2 * Y ≤ 2 ∨ Y + 2 * X ≤ 2) :
    X * Y ≤ 3 / 8 * (X + Y) := by
  rcases h with h | h
  · rcases le_total Y (3 / 8) with h1 | h1
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h), sq_nonneg (Y - 19 / 32)]
  · rcases le_total X (3 / 8) with h1 | h1
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h), sq_nonneg (X - 19 / 32)]

/-- Two rows with limited conflicts. -/
theorem two_rows_ge {i k : ι} (hik : i ≠ k) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ l, x i l * x k l ≤ 3 / 8 * (x i l + x k l)) {e e' : ℝ} (h1 : r i + ∑ l, x i l = 2 - e)
    (h2 : r k + ∑ l, x k l = 2 - e') :
    (2 - e) * (2 - e') - 3 / 8 * ((2 - e) + (2 - e')) ≤ cnt x r {i, k} univ := by
  have h3 := sum_le_sum fun l (_ : l ∈ univ) => h l
  rw [← mul_sum, sum_add_distrib] at h3
  rw [cnt_pair hik, h1, h2]
  linarith [hr i, hr k]

theorem finish {e e' D E : ℝ} (h0 : 0 ≤ e) (h0' : 0 ≤ e') (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h : e + e' ≤ D + E ^ 2 / 2) (h1 : 0.39 * E + 0.22 * D ≤ 0.13315) :
    2 - D ≤ (2 - e) * (2 - e') - 3 / 8 * ((2 - e) + (2 - e')) := by
  have h2 : E ^ 2 ≤ 0.3415 * E := by nlinarith
  nlinarith [mul_nonneg h0 h0']

/-- The mass and the slots of the merged row. -/
theorem merged_row {i k : ι} {j : κ} {ai ak : ℝ} (hu0 : 0 ≤ x i j) (hb0 : 0 ≤ x k j)
    (hu : x i j ≤ 1) (hb : x k j ≤ 1) (ai0 : 0 ≤ ai) (ak0 : 0 ≤ ak)
    (hi : r i + ∑ l, x i l = 2 - ai) (hk : r k + ∑ l, x k l = 2 - ak) :
    ∃ e, 0 ≤ e ∧ e ≤ ai + ak + (2 - x i j - x k j) ^ 2 / 2 ∧
      (x i j * r k + x k j * r i) + ∑ l, lightRow x i k j l = 2 - e := by
  refine ⟨2 * ((1 - x i j) * (1 - x k j)) + x i j * ak + x k j * ai, ?_, ?_, ?_⟩
  · have := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb)
    have := mul_nonneg hu0 ak0
    have := mul_nonneg hb0 ai0
    linarith
  · nlinarith [sq_nonneg (x i j - x k j), mul_nonneg (sub_nonneg.mpr hu) ak0,
      mul_nonneg (sub_nonneg.mpr hb) ai0]
  · rw [sum_lightRow]
    linear_combination x i j * hk + x k j * hi

omit [Fintype κ] in
theorem lightRow_le (hx : ∀ i j, 0 ≤ x i j) {i k : ι} {j : κ} (hu : x i j ≤ 1) (hb : x k j ≤ 1)
    (l : κ) : lightRow x i k j l ≤ x i l + x k l := by
  unfold lightRow
  split_ifs
  · exact add_nonneg (hx _ _) (hx _ _)
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (hx k l), mul_nonneg (sub_nonneg.mpr hb) (hx i l)]

section few
variable [Fintype ι]

/-- **Three or four rows** cannot be a counterexample. Every row has at most one slot in a resource
with two slots; for five or more rows, the lower bound is enough. -/
theorem Sys.matching_case (h : Sys S x r a)
    (hU : ∀ i ∈ S, ∀ j j', (ends S x j).card = 2 → (ends S x j').card = 2 → 0 < x i j →
      0 < x i j' → j = j') (hS : 3 ≤ S.card) (hD : ∑ i ∈ S, a i ≤ 1) :
    2 - ∑ i ∈ S, a i ≤ cnt x r S univ := by
  by_contra hneg
  push Not at hneg
  obtain ⟨D, hDdef⟩ : ∃ D, D = ∑ i ∈ S, a i := ⟨_, rfl⟩
  have D0 : 0 ≤ D := hDdef ▸ sum_nonneg fun i _ => h.deficit i
  have l2 := log_two_bounds
  let B : Finset κ := univ.filter fun j => (ends S x j).card = 2
  have hB : ∀ {j}, j ∈ B ↔ (ends S x j).card = 2 := fun {j} => by simp [B]
  let y : ι → ℝ := fun i => ∑ j ∈ B, x i j
  have y_eq : ∀ i ∈ S, ∀ j ∈ B, 0 < x i j → y i = x i j := by
    intro i hi j hj hij
    refine sum_eq_single_of_mem j hj fun j' hj' hne => ?_
    by_contra h0
    exact hne (hU i hi j' j (hB.mp hj') (hB.mp hj) ((h.slot i j').lt_of_ne' h0) hij)
  have y_pos : ∀ i, y i ≠ 0 → ∃ j ∈ B, 0 < x i j := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := exists_ne_zero_of_sum_ne_zero hi
    exact ⟨j, hj, (h.slot i j).lt_of_ne' hij⟩
  have y_le : ∀ i ∈ S, y i ≤ 1 := by
    intro i hi
    by_cases h0 : y i = 0
    · rw [h0]; norm_num
    obtain ⟨j, hj, hij⟩ := y_pos i h0
    rw [y_eq i hi j hj hij]
    obtain ⟨k, hk, hki⟩ := exists_mem_ne (by rw [hB.mp hj]; norm_num) i
    have hk := mem_ends.mp hk
    exact h.le_one hi hk.1 hki.symm hk.2
  -- the lower bound, compared with `2 - D`
  have master : ∑ j ∈ B, gn S x j + 0.14 * (2 * S.card - ∑ i ∈ S, y i) + 0.22 * D < 0.69315 := by
    have h1 := h.exp_le.trans_lt hneg
    rw [← hDdef] at h1 hD
    have h2 := (Real.lt_log_iff_exp_lt (by linarith)).mpr h1
    have h3 : Real.log (2 - D) ≤ Real.log 2 - D / 2 := by
      have := Real.log_le_sub_one_of_pos (x := (2 - D) / 2) (by linarith)
      rw [Real.log_div (by linarith) (by norm_num)] at this
      linarith
    have h4 : 0.14 * ∑ j ∈ univ \ B, ∑ i ∈ S, x i j ≤ ∑ j ∈ univ \ B, gn S x j := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => h.gn_ge fun h' => ?_
      exact (mem_sdiff.mp hj).2 (hB.mpr h')
    have h5 := sum_sdiff (f := gn S x) (subset_univ B)
    have h6 := sum_sdiff (f := fun j => ∑ i ∈ S, x i j) (subset_univ B)
    have h7 : ∑ j, ∑ i ∈ S, x i j = 2 * S.card - D - ∑ i ∈ S, r i := by
      rw [sum_comm, sum_congr rfl fun i hi =>
        (by linarith [h.row i hi] : ∑ j, x i j = 2 - a i - r i), sum_sub_distrib, sum_sub_distrib,
        sum_const, nsmul_eq_mul, hDdef]
      ring
    have h8 : ∑ j ∈ B, ∑ i ∈ S, x i j = ∑ i ∈ S, y i := sum_comm
    have h9 : 0.14 * (∑ i ∈ S, r i - D) ≤ ∑ i ∈ S, (r i - a i) / 2 * Real.log 2 := by
      rw [hDdef, ← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun i _ => ?_
      nlinarith [h.private_ge i]
    linarith
  have hG : 0 ≤ ∑ j ∈ B, gn S x j := sum_nonneg fun j _ => h.gn_nonneg j
  have hn : S.card ≤ 4 := by
    have h1 : ∑ i ∈ S, y i ≤ S.card := by
      simpa using sum_le_sum y_le
    have h2 : (S.card : ℝ) < 5 := by linarith
    have : S.card < 5 := by exact_mod_cast h2
    omega
  have hn3 : (3 : ℝ) ≤ S.card := by exact_mod_cast hS
  -- a resource with two slots
  obtain ⟨p, hp, hyp⟩ : ∃ p ∈ S, y p ≠ 0 := by
    by_contra h0
    push Not at h0
    rw [sum_eq_zero h0] at master
    linarith
  obtain ⟨j, hj, hpj⟩ := y_pos p hyp
  obtain ⟨k, hkp, hends⟩ : ∃ k, p ≠ k ∧ ends S x j = {p, k} := by
    obtain ⟨u, v, huv, e⟩ := card_eq_two.mp (hB.mp hj)
    have : p ∈ ends S x j := mem_ends.mpr ⟨hp, hpj⟩
    rw [e, mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact ⟨v, huv, e⟩
    · exact ⟨u, huv.symm, by rw [e, pair_comm]⟩
  have hk : k ∈ S ∧ 0 < x k j := mem_ends.mp (hends ▸ mem_insert_of_mem (mem_singleton_self k))
  have hu1 : x p j ≤ 1 := h.le_one hp hk.1 hkp hk.2
  have hb1 : x k j ≤ 1 := h.le_one hk.1 hp hkp.symm hpj
  obtain ⟨R, hR⟩ : ∃ R, R = (S.erase p).erase k := ⟨_, rfl⟩
  have memR : ∀ {q}, q ∈ R ↔ q ≠ k ∧ q ≠ p ∧ q ∈ S := fun {q} => by rw [hR]; simp
  have hkS : k ∈ S.erase p := mem_erase.mpr ⟨hkp.symm, hk.1⟩
  have cardR : R.card + 2 = S.card := by
    rw [hR, card_erase_of_mem hkS, card_erase_of_mem hp]
    omega
  have sumS : ∀ f : ι → ℝ, ∑ i ∈ S, f i = f p + (f k + ∑ i ∈ R, f i) := fun f => by
    rw [hR, add_sum_erase _ _ hkS, add_sum_erase _ _ hp]
  have other : ∀ j' ∈ B, j' ≠ j → ends S x j' ⊆ R := by
    intro j' hj' hne q hq
    have hq := mem_ends.mp hq
    refine memR.mpr ⟨?_, ?_, hq.1⟩
    · rintro rfl
      exact hne (hU q hq.1 j' j (hB.mp hj') (hB.mp hj) hq.2 hk.2)
    · rintro rfl
      exact hne (hU q hq.1 j' j (hB.mp hj') (hB.mp hj) hq.2 hpj)
  have R_other : ∀ q ∈ R, ∀ j' ∈ B, 0 < x q j' → j' ≠ j := by
    rintro q hq j' _ hpos rfl
    have hq := memR.mp hq
    have := mem_ends.mpr ⟨hq.2.2, hpos⟩
    rw [hends, mem_insert, mem_singleton] at this
    exact this.elim hq.2.1 hq.1
  have gj := h.gn_two hkp hends
  have zero_j := eq_zero_of_ends h.slot hends
  rw [sumS y, y_eq p hp j hj hpj, y_eq k hk.1 j hj hk.2] at master
  have merge1 := merge_light hp hk.1 hkp h.slot h.r_nonneg zero_j
  obtain ⟨e, e0, e_le, e_eq⟩ := merged_row (x := x) (r := r) (j := j) (h.slot p j) (h.slot k j)
    hu1 hb1 (h.deficit p) (h.deficit k) (h.row p hp) (h.row k hk.1)
  have slot1 : ∀ q l, 0 ≤ Function.update x k (lightRow x p k j) q l := by
    intro q l
    by_cases hq : q = k
    · subst hq; rw [Function.update_self]; exact lightRow_nonneg h.slot _ _ _ _
    · rw [Function.update_of_ne hq]; exact h.slot q l
  have r1 : ∀ q, 0 ≤ Function.update r k (x p j * r k + x k j * r p) q := by
    intro q
    by_cases hq : q = k
    · subst hq
      rw [Function.update_self]
      exact add_nonneg (mul_nonneg (h.slot _ _) (h.r_nonneg _))
        (mul_nonneg (h.slot _ _) (h.r_nonneg _))
    · rw [Function.update_of_ne hq]; exact h.r_nonneg q
  -- if two of the four slots lie in the same merged row, there is little conflict
  have near : ∀ {q q' : ι} {l : κ}, q ∈ S → q' ∈ S → q ≠ q' → 0 < x q l → 0 < x q' l →
      ∀ {Y : ℝ}, x q l + x q' l + Y ≤ ∑ i ∈ S, x i l → (x q l + x q' l) + 2 * Y ≤ 2 := by
    intro q q' l hq hq' _ h1 h2 Y hY
    have := h.col l q hq h1
    have := h.col l q' hq' h2
    linarith
  have memS : ∀ q ∈ S, q = p ∨ q = k ∨ q ∈ R := fun q hq => by
    by_cases h1 : q = p
    · exact Or.inl h1
    by_cases h2 : q = k
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (memR.mpr ⟨h2, h1, hq⟩))
  -- a resource with a slot in row `p` or `k` and exactly one further slot is `j`
  have only_j : ∀ {q q' : ι} {l : κ}, q ∈ S → q ∉ R → q' ∈ S → q ≠ q' → 0 < x q l → 0 < x q' l →
      (∀ i ∈ S, i ≠ q → i ≠ q' → ¬0 < x i l) → l = j := by
    intro q q' l hq hqR hq' hne h1 h2 h3
    by_contra hl
    have e : ends S x l = {q, q'} := by
      ext i
      rw [mem_ends, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hi, hpos⟩
        by_contra h0
        rw [not_or] at h0
        exact h3 i hi h0.1 h0.2 hpos
      · rintro (rfl | rfl)
        exacts [⟨hq, h1⟩, ⟨hq', h2⟩]
    have := other l (hB.mpr (by rw [e, card_pair hne])) hl (mem_ends.mpr ⟨hq, h1⟩)
    exact hqR this
  have hpR : p ∉ R := fun h' => (memR.mp h').2.1 rfl
  have hkR : k ∉ R := fun h' => (memR.mp h').1 rfl
  have L0 := lightRow_nonneg h.slot p k j
  have L1 := lightRow_le h.slot hu1 hb1
  have Lj : lightRow x p k j j = 0 := ite_eq_left rfl
  rcases (by omega : R.card = 1 ∨ R.card = 2) with hc | hc
  · -- three rows
    obtain ⟨c, rfl⟩ := card_eq_one.mp hc
    have hcR := memR.mp (mem_singleton_self c)
    have yc : y c = 0 := by
      by_contra h0
      obtain ⟨j', hj', hpos⟩ := y_pos c h0
      have := card_le_card (other j' hj' (R_other c (mem_singleton_self c) j' hj' hpos))
      rw [hB.mp hj', card_singleton] at this
      omega
    have hcard : (S.card : ℝ) = 3 := by
      have : S.card = 3 := by omega
      exact_mod_cast this
    rw [sum_singleton, yc, hcard] at master
    have g1 := single_le_sum (f := gn S x) (fun j _ => h.gn_nonneg j) hj
    have g2 := gj.2 (by linarith [gj.1])
    rw [show S.erase p = {k, c} by rw [← insert_erase hkS, ← hR]] at merge1
    have hD' : D = a p + (a k + a c) := by rw [hDdef, sumS a, sum_singleton]
    have conflict : ∀ l, lightRow x p k j l * x c l ≤ 3 / 8 * (lightRow x p k j l + x c l) := by
      intro l
      rcases (L0 l).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_add]
        exact mul_nonneg (by norm_num) (h.slot _ _)
      rcases (h.slot c l).eq_or_lt with c0 | c0
      · rw [← c0, mul_zero, add_zero]
        exact mul_nonneg (by norm_num) (L0 l)
      have hl : l ≠ j := by
        rintro rfl
        exact h0.ne' Lj
      have hs := sumS fun i => x i l
      rw [sum_singleton] at hs
      refine conflict_le (L0 l) (h.slot _ _) (Or.inl ?_)
      by_cases p0 : 0 < x p l
      · by_cases k0 : 0 < x k l
        · have := near hp hk.1 hkp p0 k0 (Y := x c l) (by linarith)
          linarith [L1 l]
        · refine absurd (only_j hp hpR hcR.2.2 hcR.2.1.symm p0 c0 fun i hi i1 i2 => ?_) hl
          rcases memS i hi with rfl | rfl | hi'
          exacts [absurd rfl i1, k0, absurd (mem_singleton.mp hi') i2]
      · have k0 : 0 < x k l := by linarith [L1 l]
        refine absurd (only_j hk.1 hkR hcR.2.2 hcR.1.symm k0 c0 fun i hi i1 i2 => ?_) hl
        rcases memS i hi with rfl | rfl | hi'
        exacts [p0, absurd rfl i1, absurd (mem_singleton.mp hi') i2]
    have fin := two_rows_ge (x := Function.update x k (lightRow x p k j))
      (r := Function.update r k (x p j * r k + x k j * r p)) (e := e) (e' := a c) hcR.1.symm r1
      (fun l => by
        rw [Function.update_self, Function.update_of_ne hcR.1]
        exact conflict l)
      (by rw [Function.update_self, Function.update_self]; exact e_eq)
      (by rw [Function.update_of_ne hcR.1, Function.update_of_ne hcR.1]; exact h.row c hcR.2.2)
    have := finish (D := D) (E := 2 - x p j - x k j) e0 (h.deficit c) D0 (by linarith)
      (by rw [hD']; linarith) (by linarith)
    rw [← hDdef] at hneg
    linarith
  · -- four rows, in two pairs
    obtain ⟨c, g, hcg, rfl⟩ := card_eq_two.mp hc
    have hcR := memR.mp (mem_insert_self c {g})
    have hgR := memR.mp (mem_insert_of_mem (mem_singleton_self g) : g ∈ ({c, g} : Finset ι))
    have hcard : (S.card : ℝ) = 4 := by
      have : S.card = 4 := by omega
      exact_mod_cast this
    obtain ⟨j', hj', hjj, hends'⟩ : ∃ j' ∈ B, j' ≠ j ∧ ends S x j' = {c, g} := by
      have : ∃ q ∈ ({c, g} : Finset ι), y q ≠ 0 := by
        by_contra h0
        push Not at h0
        rw [sum_eq_zero h0, hcard] at master
        linarith
      obtain ⟨q, hq, hyq⟩ := this
      obtain ⟨j', hj', hpos⟩ := y_pos q hyq
      have hne := R_other q hq j' hj' hpos
      exact ⟨j', hj', hne, eq_of_subset_of_card_le (other j' hj' hne) (by rw [hB.mp hj', hc])⟩
    have hc' : c ∈ S ∧ 0 < x c j' := mem_ends.mp (hends' ▸ mem_insert_self c _)
    have hg' : g ∈ S ∧ 0 < x g j' :=
      mem_ends.mp (hends' ▸ mem_insert_of_mem (mem_singleton_self g))
    have hu2 : x c j' ≤ 1 := h.le_one hc'.1 hg'.1 hcg hg'.2
    have hb2 : x g j' ≤ 1 := h.le_one hg'.1 hc'.1 hcg.symm hc'.2
    have gj' := h.gn_two hcg hends'
    rw [sum_pair hcg, y_eq c hc'.1 j' hj' hc'.2, y_eq g hg'.1 j' hj' hg'.2, hcard] at master
    have g1 : gn S x j + gn S x j' ≤ ∑ l ∈ B, gn S x l := by
      rw [← sum_pair hjj.symm]
      exact sum_le_sum_of_subset_of_nonneg (insert_subset hj (singleton_subset_iff.mpr hj'))
        fun l _ _ => h.gn_nonneg l
    have g2 := gj.2 (by linarith [gj.1, gj'.1])
    have g3 := gj'.2 (by linarith [gj.1, gj'.1])
    have hD' : D = a p + (a k + (a c + a g)) := by rw [hDdef, sumS a, sum_pair hcg]
    have zero_j' := eq_zero_of_ends h.slot hends'
    obtain ⟨e', e0', e_le', e_eq'⟩ := merged_row (x := x) (r := r) (j := j') (h.slot c j')
      (h.slot g j') hu2 hb2 (h.deficit c) (h.deficit g) (h.row c hc'.1) (h.row g hg'.1)
    have M0 := lightRow_nonneg h.slot c g j'
    have M1 := lightRow_le h.slot hu2 hb2
    have Mj : lightRow x c g j' j' = 0 := ite_eq_left rfl
    -- the second merge
    have hcS1 : c ∈ S.erase p := mem_erase.mpr ⟨hcR.2.1, hc'.1⟩
    have hgS1 : g ∈ S.erase p := mem_erase.mpr ⟨hgR.2.1, hg'.1⟩
    have merge2 := merge_light hcS1 hgS1 hcg slot1 r1 (j := j') (fun q hq q1 q2 => by
      by_cases hqk : q = k
      · subst hqk
        rw [Function.update_self, lightRow, ite_eq_right hjj, zero_j' q hk.1 q1 q2,
          zero_j' p hp hcR.2.1.symm hgR.2.1.symm]
        ring
      · rw [Function.update_of_ne hqk]
        exact zero_j' q (mem_of_mem_erase hq) q1 q2)
    have eS : (S.erase p).erase c = {k, g} := by
      have e1 : S.erase p = {k, c, g} := by rw [← insert_erase hkS, ← hR]
      rw [e1, insert_comm, erase_insert]
      simp [hcR.1, hcg]
    have eL : lightRow (Function.update x k (lightRow x p k j)) c g j' = lightRow x c g j' := by
      funext l
      simp only [lightRow, Function.update_of_ne hcR.1, Function.update_of_ne hgR.1]
    rw [eS, eL, Function.update_of_ne hcR.1, Function.update_of_ne hgR.1,
      Function.update_of_ne hcR.1, Function.update_of_ne hgR.1] at merge2
    have conflict : ∀ l, lightRow x p k j l * lightRow x c g j' l ≤
        3 / 8 * (lightRow x p k j l + lightRow x c g j' l) := by
      intro l
      rcases (L0 l).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_add]
        exact mul_nonneg (by norm_num) (M0 l)
      rcases (M0 l).eq_or_lt with h0' | h0'
      · rw [← h0', mul_zero, add_zero]
        exact mul_nonneg (by norm_num) (L0 l)
      have hl : l ≠ j := by
        rintro rfl
        exact h0.ne' Lj
      have hs := sumS fun i => x i l
      rw [sum_pair hcg] at hs
      have := L1 l
      have := M1 l
      have := h.slot p l
      have := h.slot k l
      have := h.slot c l
      have := h.slot g l
      by_cases pk : 0 < x p l ∧ 0 < x k l
      · refine conflict_le (L0 l) (M0 l) (Or.inl ?_)
        have := near hp hk.1 hkp pk.1 pk.2 (Y := x c l + x g l) (by linarith)
        linarith
      by_cases cg : 0 < x c l ∧ 0 < x g l
      · refine conflict_le (L0 l) (M0 l) (Or.inr ?_)
        have := near hc'.1 hg'.1 hcg cg.1 cg.2 (Y := x p l + x k l) (by linarith)
        linarith
      exfalso
      obtain ⟨q, hq, hqR, hq0, hqo⟩ : ∃ q ∈ S, q ∉ ({c, g} : Finset ι) ∧ 0 < x q l ∧
          ∀ i, i = p ∨ i = k → i ≠ q → ¬0 < x i l := by
        by_cases p0 : 0 < x p l
        · refine ⟨p, hp, hpR, p0, ?_⟩
          rintro i (rfl | rfl) hi
          exacts [absurd rfl hi, fun k0 => pk ⟨p0, k0⟩]
        · refine ⟨k, hk.1, hkR, by linarith, ?_⟩
          rintro i (rfl | rfl) hi
          exacts [p0, absurd rfl hi]
      obtain ⟨q', hq', hq0', hqo'⟩ : ∃ q' ∈ ({c, g} : Finset ι), 0 < x q' l ∧
          ∀ i ∈ ({c, g} : Finset ι), i ≠ q' → ¬0 < x i l := by
        by_cases c0 : 0 < x c l
        · refine ⟨c, mem_insert_self _ _, c0, fun i hi hne => ?_⟩
          rw [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl
          exacts [absurd rfl hne, fun g0 => cg ⟨c0, g0⟩]
        · refine ⟨g, mem_insert_of_mem (mem_singleton_self g), by linarith, fun i hi hne => ?_⟩
          rw [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl
          exacts [c0, absurd rfl hne]
      refine hl (only_j hq hqR (memR.mp hq').2.2 (fun h' => hqR (h' ▸ hq')) hq0 hq0'
        fun i hi i1 i2 => ?_)
      rcases memS i hi with h' | h' | h'
      exacts [hqo i (Or.inl h') i1, hqo i (Or.inr h') i1, hqo' i h' i2]
    have hkg : k ≠ g := hgR.1.symm
    have r2 : ∀ q, 0 ≤ Function.update (Function.update r k (x p j * r k + x k j * r p)) g
        (x c j' * r g + x g j' * r c) q := by
      intro q
      by_cases hq : q = g
      · subst hq
        rw [Function.update_self]
        exact add_nonneg (mul_nonneg (h.slot _ _) (h.r_nonneg _))
          (mul_nonneg (h.slot _ _) (h.r_nonneg _))
      · rw [Function.update_of_ne hq]
        exact r1 q
    have fin := two_rows_ge
      (x := Function.update (Function.update x k (lightRow x p k j)) g (lightRow x c g j'))
      (r := Function.update (Function.update r k (x p j * r k + x k j * r p)) g
        (x c j' * r g + x g j' * r c)) (e := e) (e' := e') hkg r2
      (fun l => by
        rw [Function.update_self, Function.update_of_ne hkg, Function.update_self]
        exact conflict l)
      (by simp only [Function.update_of_ne hkg, Function.update_self]; exact e_eq)
      (by simp only [Function.update_self]; exact e_eq')
    have hE : 0 ≤ 2 - x p j - x k j := by linarith
    have hE' : 0 ≤ 2 - x c j' - x g j' := by linarith
    have := finish (D := D) (E := (2 - x p j - x k j) + (2 - x c j' - x g j')) e0 e0' D0
      (by linarith) (by rw [hD']; nlinarith [mul_nonneg hE hE']) (by linarith)
    rw [← hDdef] at hneg
    linarith

/-- **The count of a system** is at least `2 - ∑ a i`, if this is at least `1`. -/
theorem Sys.two_sub_le_cnt (n : ℕ) : ∀ (S : Finset ι) (x : ι → κ → ℝ) (r a : ι → ℝ), S.card = n →
    S.Nonempty → Sys S x r a → ∑ i ∈ S, a i ≤ 1 → 2 - ∑ i ∈ S, a i ≤ cnt x r S univ := by
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  -- a slot of mass one in a resource with two slots
  have one : ∀ (S : Finset ι) (x : ι → κ → ℝ) (r a : ι → ℝ), S.card = n → Sys S x r a →
      ∑ i ∈ S, a i ≤ 1 → ∀ {i k : ι} {j : κ}, i ≠ k → ends S x j = {i, k} → x i j = 1 →
        2 - ∑ i ∈ S, a i ≤ cnt x r S univ := by
    intro S x r a hS h hD i k j hik hj h1
    have hi := (mem_ends.mp (hj ▸ mem_insert_self i _ : i ∈ ends S x j)).1
    have hk := (mem_ends.mp (hj ▸ mem_insert_of_mem (mem_singleton_self k) : k ∈ ends S x j)).1
    obtain ⟨x', r', a', h', ha', hle⟩ := h.merge_one hik hj h1
    have := ihn (S.erase i).card (by rw [← hS]; exact card_erase_lt_of_mem hi) _ x' r' a' rfl
      ⟨k, mem_erase.mpr ⟨hik.symm, hk⟩⟩ h' (ha'.trans hD)
    linarith
  have main : ∀ (N : ℕ) (S : Finset ι) (x : ι → κ → ℝ) (r a : ι → ℝ),
      ((S ×ˢ univ).filter fun e : ι × κ => 0 < x e.1 e.2).card = N → S.card = n → S.Nonempty →
        Sys S x r a → ∑ i ∈ S, a i ≤ 1 → 2 - ∑ i ∈ S, a i ≤ cnt x r S univ := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
    intro S x r a hN hS hne h hD
    by_cases hU : ∀ i ∈ S, ∀ j j', (ends S x j).card = 2 → (ends S x j').card = 2 → 0 < x i j →
        0 < x i j' → j = j'
    · rcases (by have := hne.card_pos; omega : S.card = 1 ∨ S.card = 2 ∨ 3 ≤ S.card) with
        h1 | h2 | h3
      · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
        rw [cnt_single, h.row i (mem_singleton_self i), sum_singleton]
      · obtain ⟨i, k, hik, rfl⟩ := card_eq_two.mp h2
        have hi := mem_insert_self i {k}
        have hk : k ∈ ({i, k} : Finset ι) := mem_insert_of_mem (mem_singleton_self k)
        have bin : ∀ l, 0 < x i l → 0 < x k l → (ends {i, k} x l).card = 2 := by
          intro l h1 h2
          rw [ends, filter_true_of_mem, card_pair hik]
          intro q hq
          rcases mem_insert.mp hq with rfl | hq
          · exact h1
          · rw [mem_singleton.mp hq]
            exact h2
        have hle : ∑ l, x i l * x k l ≤ 1 := by
          by_cases h0 : ∃ l, 0 < x i l ∧ 0 < x k l
          · obtain ⟨l, h1, h2⟩ := h0
            rw [sum_eq_single l (fun l' _ hl' => ?_) (by simp)]
            · have := h.le_one hi hk hik h2
              have := h.le_one hk hi hik.symm h1
              nlinarith
            · by_contra h3
              have p1 := (h.slot i l').lt_of_ne' (left_ne_zero_of_mul h3)
              have p2 := (h.slot k l').lt_of_ne' (right_ne_zero_of_mul h3)
              exact hl' (hU i hi l' l (bin l' p1 p2) (bin l h1 h2) p1 h1)
          · push Not at h0
            refine (sum_nonpos fun l _ => ?_).trans zero_le_one
            rcases (h.slot i l).eq_or_lt with h1 | h1
            · rw [← h1, zero_mul]
            · exact mul_nonpos_of_nonneg_of_nonpos (h.slot i l) (h0 l h1)
        rw [sum_pair hik] at hD ⊢
        rw [cnt_pair hik, h.row i hi, h.row k hk]
        nlinarith [mul_nonneg (h.deficit i) (h.deficit k)]
      · exact h.matching_case hU h3 hD
    · push Not at hU
      obtain ⟨i, hi, j, j', hj, hj', hij, hij', hjj⟩ := hU
      -- mass is moved to the resource with the smaller remaining count
      have key : ∀ j j', (ends S x j).card = 2 → (ends S x j').card = 2 → 0 < x i j → 0 < x i j' →
          j ≠ j' → cnt x r (S.erase i) (univ.erase j) ≤ cnt x r (S.erase i) (univ.erase j') →
            2 - ∑ i ∈ S, a i ≤ cnt x r S univ := by
        intro j j' hj hj' hij hij' hjj hM
        have partner : ∀ l, (ends S x l).card = 2 → 0 < x i l →
            ∃ k, i ≠ k ∧ ends S x l = {i, k} := by
          intro l hl hil
          obtain ⟨u, v, huv, e⟩ := card_eq_two.mp hl
          have : i ∈ ends S x l := mem_ends.mpr ⟨hi, hil⟩
          rw [e, mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact ⟨v, huv, e⟩
          · exact ⟨u, huv.symm, by rw [e, pair_comm]⟩
        obtain ⟨k, hik, hk⟩ := partner j hj hij
        obtain ⟨k', hik', hk'⟩ := partner j' hj' hij'
        have hkS := mem_ends.mp (hk ▸ mem_insert_of_mem (mem_singleton_self k) : k ∈ ends S x j)
        have h1 : x i j ≤ 1 := h.le_one hi hkS.1 hik hkS.2
        have vj : ∀ t, shift x i j j' t j = x i j + t := fun t => by simp [shift, hjj]
        rcases le_total (1 - x i j) (x i j') with ht | ht
        · obtain ⟨h2, h3⟩ := h.move hjj hik hik' hk hk' (sub_nonneg.mpr h1) le_rfl ht hM
          refine (one S _ r a hS h2 hD hik (j := j) ?_ ?_).trans h3
          · rw [← hk]
            refine filter_congr fun q _ => ?_
            by_cases hq : q = i
            · subst hq
              rw [Function.update_self, vj]
              constructor <;> intro _ <;> linarith
            · rw [Function.update_of_ne hq]
          · rw [Function.update_self, vj]
            ring
        · obtain ⟨h2, h3⟩ := h.move hjj hik hik' hk hk' (h.slot i j') ht le_rfl hM
          refine (ihN _ ?_ S _ r a rfl hS hne h2 hD).trans h3
          rw [← hN]
          refine card_lt_card ⟨fun e he => ?_, fun hsub => ?_⟩
          · rw [mem_filter] at he ⊢
            refine ⟨he.1, ?_⟩
            obtain ⟨q, l⟩ := e
            have hpos := he.2
            simp only at hpos ⊢
            by_cases hq : q = i
            · subst hq
              rw [Function.update_self] at hpos
              by_cases l1 : l = j
              · subst l1; exact hij
              by_cases l2 : l = j'
              · subst l2; exact hij'
              · simpa [shift, l1, l2] using hpos
            · rwa [Function.update_of_ne hq] at hpos
          · have h4 : (i, j') ∈ (S ×ˢ univ).filter fun e : ι × κ => 0 < x e.1 e.2 :=
              mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_univ _⟩, hij'⟩
            have h5 := (mem_filter.mp (hsub h4)).2
            simp [shift, hjj.symm] at h5
      rcases le_total (cnt x r (S.erase i) (univ.erase j)) (cnt x r (S.erase i) (univ.erase j'))
        with hM | hM
      · exact key j j' hj hj' hij hij' hjj hM
      · exact key j' j hj' hj hij' hij hjj.symm hM
  exact fun S x r a hS hne h hD => main _ S x r a rfl hS hne h hD

/-- Both bounds for the count of a system. -/
theorem Sys.max_le_cnt (h : Sys S x r a) (hne : S.Nonempty) :
    max 1 (2 - ∑ i ∈ S, a i) ≤ cnt x r S univ := by
  refine max_le h.one_le_cnt ?_
  rcases le_total (∑ i ∈ S, a i) 1 with hD | hD
  · exact Sys.two_sub_le_cnt _ S x r a rfl hne h hD
  · linarith [h.one_le_cnt]

end few

end NoOverlap

module

public import UnusedClasses.Weighted

/-!
# Averaging a row

A row `i` with a half `A i` is replaced by a row in which all labels of the half have the same
conflicts `α`, and all other labels the same conflicts `β`. `Split` lists what is needed so that the
result is a system of the same kind (`average_fractional`) and the probability of no conflict does
not increase (`mean_average_le`). There are three cases: two nested halves (`split_nested`), one
partner (`split_one`) and two partners with conflicts of weight at most `1 / 4` (`split_two`).
-/

@[expose] public noncomputable section
open Finset NestedHalves
open Transversals (pairProduct pairProduct_insert)
open scoped Classical
namespace UnusedClasses

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]
variable {w : (Σ r, L r) → ℝ} {t : (Σ r, L r) → (Σ r, L r) → ℝ} {A : ∀ r, Finset (L r)} {i : R}
variable {α β : (Σ r, L r) → ℝ}

/-- The conflicts after averaging row `i`. -/
def average (A : ∀ r, Finset (L r)) (t : (Σ r, L r) → (Σ r, L r) → ℝ) (i : R)
    (α β : (Σ r, L r) → ℝ) (u v : Σ r, L r) : ℝ :=
  if u.1 = i then if v.1 = i then 0 else if u.2 ∈ A u.1 then α v else β v
  else if v.1 = i then if v.2 ∈ A v.1 then α u else β u else t u v

/-- Admissible conflicts `α` and `β` of the two halves of row `i`. -/
structure Split (w : (Σ r, L r) → ℝ) (t : (Σ r, L r) → (Σ r, L r) → ℝ) (i : R)
    (α β : (Σ r, L r) → ℝ) : Prop where
  left_nonneg : ∀ v, 0 ≤ α v
  right_nonneg : ∀ v, 0 ≤ β v
  add : ∀ v, α v + β v = 2 * load w t v i
  left_degree : ∑ v, w v * α v ≤ 1 / 2
  right_degree : ∑ v, w v * β v ≤ 1 / 2
  left_mono : ∀ u v, u.1 = v.1 → (∀ z, t u z ≤ t v z) → α u ≤ α v
  right_mono : ∀ u v, u.1 = v.1 → (∀ z, t u z ≤ t v z) → β u ≤ β v
  left_rational : Rational w → (∀ u, Rational (t u)) → Rational α
  right_rational : Rational w → (∀ u, Rational (t u)) → Rational β
  count : ∀ S : Finset R, i ∉ S → ∀ x : ∀ r, L r,
    1 / 2 * ∏ j ∈ S, (1 - α ⟨j, x j⟩) + 1 / 2 * ∏ j ∈ S, (1 - β ⟨j, x j⟩) ≤
      ∑ a, w ⟨i, a⟩ * ∏ j ∈ S, (1 - t ⟨i, a⟩ ⟨j, x j⟩)

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem average_of_ne {u v : Σ r, L r} (hu : u.1 ≠ i) (hv : v.1 ≠ i) :
    average A t i α β u v = t u v := by
  rw [average, ite_eq_right hu, ite_eq_right hv]

theorem average_rational (hs : Split w t i α β) (hw : Rational w) (hr : ∀ u, Rational (t u))
    (u : Σ r, L r) : Rational (average A t i α β u) := by
  intro v
  unfold average
  split_ifs
  exacts [zero_mem _, hs.left_rational hw hr v, hs.right_rational hw hr v,
    hs.left_rational hw hr u, hs.right_rational hw hr u, hr u v]

section
variable (h0 : ∀ v, 0 ≤ w v) (ht : Fractional w t) (hA : ∑ a ∈ A i, w ⟨i, a⟩ = 1 / 2)
  (hA' : ∑ a ∈ (A i)ᶜ, w ⟨i, a⟩ = 1 / 2) (hs : Split w t i α β)
include h0 ht hs

theorem Split.left_le_one (v : Σ r, L r) : α v ≤ 1 := by
  linarith [hs.add v, hs.right_nonneg v, load_le h0 ht v i]

theorem Split.right_le_one (v : Σ r, L r) : β v ≤ 1 := by
  linarith [hs.add v, hs.left_nonneg v, load_le h0 ht v i]

omit h0 ht in
include hA hA' in
theorem load_average_self {u : Σ r, L r} (hu : u.1 ≠ i) :
    load w (average A t i α β) u i = load w t u i := by
  have e : load w (average A t i α β) u i =
      ∑ a ∈ A i, w ⟨i, a⟩ * α u + ∑ a ∈ (A i)ᶜ, w ⟨i, a⟩ * β u := by
    rw [load, ← sum_add_sum_compl (A i)]
    congr 1
    · exact sum_congr rfl fun a ha => by simp [average, hu, ha]
    · exact sum_congr rfl fun a ha => by simp [average, hu, mem_compl.mp ha]
  rw [e, ← sum_mul, ← sum_mul, hA, hA']
  linarith [hs.add u]

omit h0 ht in
include hA hA' in
theorem load_average {u : Σ r, L r} (hu : u.1 ≠ i) (j : R) :
    load w (average A t i α β) u j = load w t u j := by
  rcases eq_or_ne j i with rfl | hj
  · exact load_average_self hA hA' hs hu
  · exact sum_congr rfl fun a _ => by rw [average_of_ne hu hj]

include hA hA' in
theorem average_fractional : Fractional w (average A t i α β) where
  symm u v := by
    unfold average
    split_ifs <;> first | rfl | exact ht.symm u v
  nonneg u v := by
    unfold average
    split_ifs
    exacts [le_rfl, hs.left_nonneg v, hs.right_nonneg v, hs.left_nonneg u, hs.right_nonneg u,
      ht.nonneg u v]
  le_one u v := by
    unfold average
    split_ifs
    exacts [zero_le_one, hs.left_le_one h0 ht v, hs.right_le_one h0 ht v,
      hs.left_le_one h0 ht u, hs.right_le_one h0 ht u, ht.le_one u v]
  row u v h := by
    obtain ⟨r, a⟩ := u
    obtain ⟨s, b⟩ := v
    obtain rfl : r = s := h
    by_cases hr : r = i
    · simp only [average, hr, ite_true]
    · rw [average_of_ne hr hr]
      exact ht.row ⟨r, a⟩ ⟨r, b⟩ rfl
  degree u := by
    by_cases hu : u.1 = i
    · have h (γ : (Σ r, L r) → ℝ) (hγ : ∀ v, 0 ≤ γ v) (hd : ∑ v, w v * γ v ≤ 1 / 2)
          (he : ∀ v, average A t i α β u v = if v.1 = i then 0 else γ v) :
          ∑ v, w v * average A t i α β u v ≤ 1 / 2 := by
        refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (h0 v)) hd
        rw [he]
        split_ifs
        exacts [hγ v, le_rfl]
      by_cases h2 : u.2 ∈ A u.1
      · exact h α hs.left_nonneg hs.left_degree fun v => by
          rw [average, ite_eq_left hu, ite_eq_left h2]
      · exact h β hs.right_nonneg hs.right_degree fun v => by
          rw [average, ite_eq_left hu, ite_eq_right h2]
    · have e : ∑ v, w v * average A t i α β u v = ∑ j, load w (average A t i α β) u j :=
        Fintype.sum_sigma _
      rw [e, sum_congr rfl fun j _ => load_average hA hA' hs hu j]
      exact sum_load_le h0 ht u univ

variable [LinearOrder R]

include hA hA' in
/-- **Averaging a row** does not increase the probability of no conflict. -/
theorem mean_average_le (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) {g : (∀ r, L r) → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hgi : ∀ x a, g (Function.update x i a) = g x) :
    mean w (fun x => g x * free (average A t i α β) univ x) ≤
      mean w fun x => g x * free t univ x := by
  have ht' := average_fractional h0 ht hA hA' hs
  have hi := notMem_erase i (univ : Finset R)
  have e (s : (Σ r, L r) → (Σ r, L r) → ℝ) (symm : ∀ u v, s u v = s v u) :
      mean w (fun x => g x * free s univ x) = mean w fun x => g x *
        ((∑ a, w ⟨i, a⟩ * ∏ j ∈ univ.erase i, (1 - s ⟨i, a⟩ ⟨j, x j⟩)) *
          free s (univ.erase i) x) := by
    rw [← mean_update h1 i]
    congr 1
    ext x
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have h2 := free_insert_update symm hi x a
    rw [insert_erase (mem_univ i)] at h2
    rw [hgi, h2]
    ring
  rw [e _ ht'.symm, e _ ht.symm]
  refine mean_mono h0 fun x => mul_le_mul_of_nonneg_left ?_ (hg x)
  have e2 : free (average A t i α β) (univ.erase i) x = free t (univ.erase i) x :=
    prod_congr rfl fun j hj => prod_congr rfl fun k hk => by
      dsimp only
      rw [average_of_ne (ne_of_mem_erase hj) (ne_of_mem_erase (mem_filter.mp hk).1)]
  rw [e2]
  refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (hs.count _ hi x))
    (free_nonneg ht _ x)
  rw [← sum_add_sum_compl (A i), ← hA]
  congr 1
  · rw [sum_mul]
    refine sum_congr rfl fun a ha => congrArg _ (prod_congr rfl fun j hj => ?_)
    simp [average, ne_of_mem_erase hj, ha]
  · rw [hA, ← hA', sum_mul]
    refine sum_congr rfl fun a ha => congrArg _ (prod_congr rfl fun j hj => ?_)
    simp [average, ne_of_mem_erase hj, mem_compl.mp ha]

end

/-! ### The three kinds of rows -/

section
variable (h0 : ∀ v, 0 ≤ w v) (ht : Fractional w t)
include h0 ht

theorem split_nested (hA : ∑ a ∈ A i, w ⟨i, a⟩ = 1 / 2) (hA' : ∑ a ∈ (A i)ᶜ, w ⟨i, a⟩ = 1 / 2)
    (hn : Nested t i (A i)) : Split w t i (toHalf w t i (A i)) (toHalf w t i (A i)ᶜ) where
  left_nonneg v := toHalf_nonneg h0 ht _ v
  right_nonneg v := toHalf_nonneg h0 ht _ v
  add v := toHalf_add _ v
  left_degree := sum_toHalf_le ht h0 hA
  right_degree := sum_toHalf_le ht h0 hA'
  left_mono u v _ h := mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (h0 _)) zero_le_two
  right_mono u v _ h := mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (h0 _)) zero_le_two
  left_rational hw hr v := mul_mem (ofNat_mem _ 2) (sum_mem fun a _ => mul_mem (hw _) (hr _ _))
  right_rational hw hr v := mul_mem (ofNat_mem _ 2) (sum_mem fun a _ => mul_mem (hw _) (hr _ _))
  count S _ x := by
    rw [← sum_add_sum_compl (A i)]
    exact add_le_add
      (half_le h0 ht hA (fun a ha b hb => hn a b (iff_of_true ha hb)) S x)
      (half_le h0 ht hA'
        (fun a ha b hb => hn a b (iff_of_false (mem_compl.mp ha) (mem_compl.mp hb))) S x)

omit [Fintype R] ht in
theorem load_mono {u v : Σ r, L r} (h : ∀ z, t u z ≤ t v z) (j : R) :
    load w t u j ≤ load w t v j :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (h0 _)

omit [Fintype R] h0 ht in
theorem load_rational (hw : Rational w) (hr : ∀ u, Rational (t u)) (u : Σ r, L r) (j : R) :
    load w t u j ∈ (Rat.castHom ℝ).fieldRange :=
  sum_mem fun _ _ => mul_mem (hw _) (hr _ _)

theorem sum_mul_load_le (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) : ∑ v, w v * load w t v i ≤ 1 / 2 := by
  have e : ∑ v, w v * load w t v i = ∑ a, w ⟨i, a⟩ * ∑ v, w v * t ⟨i, a⟩ v := by
    simp only [load, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun v _ => by rw [ht.symm v]; ring
  rw [e]
  calc _ ≤ ∑ a, w ⟨i, a⟩ * (1 / 2) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ht.degree _) (h0 _)
    _ = 1 / 2 := by rw [← sum_mul, h1, one_mul]

omit h0 in
theorem load_eq_zero {j : R} (h : ∀ a v, v.1 = j → t ⟨i, a⟩ v = 0) {v : Σ r, L r}
    (hv : v.1 = j) : load w t v i = 0 :=
  sum_eq_zero fun a _ => by rw [ht.symm, h a v hv, mul_zero]

theorem split_one (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) {j : R}
    (hj : ∀ a v, v.1 ≠ j → t ⟨i, a⟩ v = 0) :
    Split w t i (fun v => load w t v i) (fun v => load w t v i) where
  left_nonneg v := load_nonneg h0 ht v i
  right_nonneg v := load_nonneg h0 ht v i
  add v := by ring
  left_degree := sum_mul_load_le h0 ht h1
  right_degree := sum_mul_load_le h0 ht h1
  left_mono u v _ h := load_mono h0 h i
  right_mono u v _ h := load_mono h0 h i
  left_rational hw hr v := load_rational hw hr v i
  right_rational hw hr v := load_rational hw hr v i
  count S _ x := by
    rw [← add_mul, add_halves, one_mul]
    by_cases h : j ∈ S
    · rw [prod_eq_single_of_mem j h fun k _ hk => by
        rw [load_eq_zero ht (fun a v hv => hj a v (hv.trans_ne hk)) rfl, sub_zero]]
      refine le_of_eq ?_
      rw [sum_congr rfl fun a _ => by rw [prod_eq_single_of_mem j h fun k _ hk => by
        rw [hj a ⟨k, x k⟩ hk, sub_zero]]]
      simp only [mul_sub, mul_one, sum_sub_distrib, h1, load]
      congr 1
      exact sum_congr rfl fun a _ => by rw [ht.symm]
    · have ne (k) (hk : k ∈ S) : k ≠ j := ne_of_mem_of_not_mem hk h
      rw [prod_eq_one fun k hk => by
        rw [load_eq_zero ht (fun a v hv => hj a v (hv.trans_ne (ne k hk))) rfl, sub_zero]]
      refine (h1 i).symm.trans_le (le_of_eq (sum_congr rfl fun a _ => ?_))
      rw [prod_eq_one fun k hk => by rw [hj a ⟨k, x k⟩ (ne k hk), sub_zero], mul_one]

omit ht in
/-- A union bound. -/
theorem one_sub_le_sum_prod (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) (ht : Fractional w t) (S : Finset R)
    (x : ∀ r, L r) :
    1 - ∑ j ∈ S, load w t ⟨j, x j⟩ i ≤ ∑ a, w ⟨i, a⟩ * ∏ j ∈ S, (1 - t ⟨i, a⟩ ⟨j, x j⟩) := by
  have h (a : L i) : 1 - ∑ j ∈ S, t ⟨i, a⟩ ⟨j, x j⟩ ≤ ∏ j ∈ S, (1 - t ⟨i, a⟩ ⟨j, x j⟩) :=
    one_sub_sum_le_prod (f := fun j => t ⟨i, a⟩ ⟨j, x j⟩) (fun _ => ht.nonneg _ _)
      fun _ => ht.le_one _ _
  refine le_trans (le_of_eq ?_) (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (h0 _))
  simp only [mul_sub, mul_one, sum_sub_distrib, h1, load, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by rw [ht.symm]

theorem split_two (h1 : ∀ r, ∑ a, w ⟨r, a⟩ = 1) {j k : R} (hjk : j ≠ k)
    (hz : ∀ a v, v.1 ≠ j → v.1 ≠ k → t ⟨i, a⟩ v = 0)
    (hj : ∑ a, w ⟨i, a⟩ * load w t ⟨i, a⟩ j ≤ 1 / 4)
    (hk : ∑ a, w ⟨i, a⟩ * load w t ⟨i, a⟩ k ≤ 1 / 4) :
    Split w t i (fun v => if v.1 = j then 2 * load w t v i else 0)
      (fun v => if v.1 = k then 2 * load w t v i else 0) := by
  have L0 (v) := load_nonneg h0 ht v i
  have nonneg (l : R) (v : Σ r, L r) : 0 ≤ if v.1 = l then 2 * load w t v i else 0 := by
    split_ifs
    exacts [mul_nonneg zero_le_two (L0 v), le_rfl]
  have degree (l : R) (hl : ∑ a, w ⟨i, a⟩ * load w t ⟨i, a⟩ l ≤ 1 / 4) :
      ∑ v, w v * (if v.1 = l then 2 * load w t v i else 0) ≤ 1 / 2 := by
    have e : ∑ v, w v * (if v.1 = l then 2 * load w t v i else 0) =
        2 * ∑ a, w ⟨i, a⟩ * load w t ⟨i, a⟩ l := by
      rw [Fintype.sum_sigma, Fintype.sum_eq_single l fun r hr => by simp [hr]]
      simp only [ite_true, load, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [ht.symm]; ring
    rw [e]
    linarith
  have mono (l : R) (u v : Σ r, L r) (h : u.1 = v.1) (h2 : ∀ z, t u z ≤ t v z) :
      (if u.1 = l then 2 * load w t u i else 0) ≤ if v.1 = l then 2 * load w t v i else 0 := by
    rw [h]
    split_ifs
    exacts [mul_le_mul_of_nonneg_left (load_mono h0 h2 i) zero_le_two, le_rfl]
  have rat (l : R) (hw : Rational w) (hr : ∀ u, Rational (t u)) :
      Rational fun v : Σ r, L r => if v.1 = l then 2 * load w t v i else 0 := fun v => by
    dsimp only
    split_ifs
    exacts [mul_mem (ofNat_mem _ 2) (load_rational hw hr v i), zero_mem _]
  have hz' (v : Σ r, L r) (h : v.1 ≠ j) (h' : v.1 ≠ k) : load w t v i = 0 :=
    load_eq_zero ht (fun a u hu => hz a u (hu.trans_ne h) (hu.trans_ne h')) rfl
  refine ⟨nonneg j, nonneg k, fun v => ?_, degree j hj, degree k hk, mono j, mono k, rat j, rat k,
    fun S _ x => ?_⟩
  · by_cases h : v.1 = j
    · simp [h, hjk]
    · by_cases h' : v.1 = k
      · simp [h', hjk.symm]
      · simp [h, h', hz' v h h']
  · refine le_trans (le_of_eq ?_) (one_sub_le_sum_prod h0 h1 ht S x)
    have p (l : R) : ∏ r ∈ S, (1 - if r = l then 2 * load w t ⟨r, x r⟩ i else 0) =
        1 - if l ∈ S then 2 * load w t ⟨l, x l⟩ i else 0 := by
      split_ifs with h
      · rw [prod_eq_single_of_mem l h fun r _ hr => by simp [hr]]
        simp
      · rw [sub_zero]
        exact prod_eq_one fun r hr => by simp [ne_of_mem_of_not_mem hr h]
    have s : ∑ r ∈ S, load w t ⟨r, x r⟩ i = (if j ∈ S then load w t ⟨j, x j⟩ i else 0) +
        if k ∈ S then load w t ⟨k, x k⟩ i else 0 := by
      have e (r) : load w t ⟨r, x r⟩ i = (if r = j then load w t ⟨r, x r⟩ i else 0) +
          if r = k then load w t ⟨r, x r⟩ i else 0 := by
        by_cases h : r = j
        · simp [h, hjk]
        · by_cases h' : r = k
          · simp [h', hjk.symm]
          · simp [h, h', hz' ⟨r, x r⟩ h h']
      rw [sum_congr rfl fun r _ => e r, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    dsimp only
    rw [p, p, s]
    split_ifs <;> ring

end
end UnusedClasses

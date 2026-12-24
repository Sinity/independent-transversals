module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Weighted matchings: reductions

`total w` is the weight of all choices of different columns, one for every row. `Bound p` is the
lower bound for it in terms of the matrix `p` with row sums `1`. It follows from the bound for two
matrices whose mixture is `p` and which differ from `p` in one row (`bound_mix`), and two rows that
fill a column can be merged (`bound_merge`).
-/

@[expose] public noncomputable section
open Finset Real
open scoped Classical
namespace WeightedClasses

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- The weight of all choices of different columns, one for every row. -/
def total (w : ι → J → ℝ) : ℝ := ∑ f : ι → J with Function.Injective f, ∏ i, w i (f i)

/-- The product of `(w / p) ^ p` over all entries. -/
def geo (w p : ι → J → ℝ) : ℝ := ∏ i, ∏ j, (w i j / p i j) ^ p i j

/-- Weights that are positive where `p` is. -/
def Adm (p w : ι → J → ℝ) : Prop := (∀ i j, 0 ≤ w i j) ∧ ∀ i j, p i j ≠ 0 → w i j ≠ 0

/-- The lower bound for all weights. -/
def Bound (p : ι → J → ℝ) : Prop :=
  ∀ w, Adm p w → 2 * geo w p ≤ 2 ^ Fintype.card ι * total w

/-- One row with weights `w q / p`. -/
def reweight (p q w : ι → J → ℝ) (i : ι) : ι → J → ℝ :=
  Function.update w i fun j => w i j * (q i j / p i j)

theorem geo_reweight {p q w : ι → J → ℝ} {i : ι} (hq : ∀ l, l ≠ i → q l = p l)
    (hpq : ∀ j, p i j = 0 → q i j = 0) :
    geo (reweight p q w i) q =
      (∏ l ∈ univ.erase i, ∏ j, (w l j / p l j) ^ p l j) * ∏ j, (w i j / p i j) ^ q i j := by
  rw [geo, ← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · refine prod_congr rfl fun l hl => prod_congr rfl fun j _ => ?_
    rw [reweight, Function.update_of_ne (ne_of_mem_erase hl), hq l (ne_of_mem_erase hl)]
  · refine prod_congr rfl fun j _ => ?_
    rw [reweight, Function.update_self]
    by_cases h : q i j = 0
    · rw [h, rpow_zero, rpow_zero]
    · have : p i j ≠ 0 := fun h' => h (hpq j h')
      congr 1
      field_simp

omit [Fintype ι] [Fintype J] in
theorem adm_reweight {p q w : ι → J → ℝ} {i : ι} (hw : Adm p w) (hp : ∀ l j, 0 ≤ p l j)
    (hq0 : ∀ j, 0 ≤ q i j) (hq : ∀ l, l ≠ i → q l = p l) (hpq : ∀ j, p i j = 0 → q i j = 0) :
    Adm q (reweight p q w i) := by
  refine ⟨fun l j => ?_, fun l j h => ?_⟩
  · by_cases hl : l = i
    · subst hl
      rw [reweight, Function.update_self]
      exact mul_nonneg (hw.1 l j) (div_nonneg (hq0 j) (hp l j))
    · rw [reweight, Function.update_of_ne hl]
      exact hw.1 l j
  · by_cases hl : l = i
    · subst hl
      have h2 : p l j ≠ 0 := fun h' => h (hpq j h')
      rw [reweight, Function.update_self]
      exact mul_ne_zero (hw.2 l j h2) (div_ne_zero h h2)
    · rw [reweight, Function.update_of_ne hl]
      rw [hq l hl] at h
      exact hw.2 l j h

omit [Fintype J] in
theorem prod_reweight (p q w : ι → J → ℝ) (i : ι) (f : ι → J) :
    ∏ l, reweight p q w i l (f l) = (∏ l, w l (f l)) * (q i (f i) / p i (f i)) := by
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (fun l => w l (f l)) (mem_univ i),
    reweight, Function.update_self, prod_congr rfl fun l hl => by
      rw [Function.update_of_ne (ne_of_mem_erase hl)]]
  ring

theorem prod_rpow {f : J → ℝ} (hf : ∀ j, 0 ≤ f j) (r : ℝ) : (∏ j, f j) ^ r = ∏ j, f j ^ r := by
  suffices h : ∀ s : Finset J, (∏ j ∈ s, f j) ^ r = ∏ j ∈ s, f j ^ r from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, mul_rpow (hf a) (prod_nonneg fun j _ => hf j), ih]

/-- **Mixtures in one row.** -/
theorem bound_mix {p q q' : ι → J → ℝ} {i : ι} {s : ℝ} (s0 : 0 < s) (s1 : s < 1)
    (hp : ∀ l j, 0 ≤ p l j) (hq0 : ∀ j, 0 ≤ q i j) (hq0' : ∀ j, 0 ≤ q' i j)
    (hq : ∀ l, l ≠ i → q l = p l) (hq' : ∀ l, l ≠ i → q' l = p l)
    (mix : ∀ j, p i j = s * q i j + (1 - s) * q' i j) (h : Bound q) (h' : Bound q') :
    Bound p := by
  have z : ∀ j, p i j = 0 → q i j = 0 := fun j hj => by
    have h1 := mix j
    have h2 := mul_nonneg s0.le (hq0 j)
    have h3 := mul_nonneg (sub_pos.mpr s1).le (hq0' j)
    exact (mul_eq_zero.mp (by linarith : s * q i j = 0)).resolve_left s0.ne'
  have z' : ∀ j, p i j = 0 → q' i j = 0 := fun j hj => by
    have h1 := mix j
    have h2 := mul_nonneg s0.le (hq0 j)
    have h3 := mul_nonneg (sub_pos.mpr s1).le (hq0' j)
    exact (mul_eq_zero.mp (by linarith : (1 - s) * q' i j = 0)).resolve_left (sub_pos.mpr s1).ne'
  intro w hw
  have a := h _ (adm_reweight hw hp hq0 hq z)
  have a' := h' _ (adm_reweight hw hp hq0' hq' z')
  rw [geo_reweight hq z] at a
  rw [geo_reweight hq' z'] at a'
  have t : s * total (reweight p q w i) + (1 - s) * total (reweight p q' w i) ≤ total w := by
    rw [total, total, total, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun f _ => ?_
    rw [prod_reweight, prod_reweight]
    have h0 : 0 ≤ ∏ l, w l (f l) := prod_nonneg fun l _ => hw.1 l _
    by_cases hf : p i (f i) = 0
    · rw [hf]; simpa using h0
    · refine le_of_eq ?_
      have := mix (f i)
      field_simp
      rw [this]
  set A := ∏ l ∈ univ.erase i, ∏ j, (w l j / p l j) ^ p l j with hA
  set X := ∏ j, (w i j / p i j) ^ q i j
  set X' := ∏ j, (w i j / p i j) ^ q' i j
  have b0 : ∀ l j, 0 ≤ w l j / p l j := fun l j => div_nonneg (hw.1 l j) (hp l j)
  have A0 : 0 ≤ A := prod_nonneg fun l _ => prod_nonneg fun j _ => rpow_nonneg (b0 l j) _
  have X0 : 0 ≤ X := prod_nonneg fun j _ => rpow_nonneg (b0 i j) _
  have X0' : 0 ≤ X' := prod_nonneg fun j _ => rpow_nonneg (b0 i j) _
  have g : geo w p = A * (X ^ s * X' ^ (1 - s)) := by
    rw [geo, ← prod_erase_mul _ _ (mem_univ i), prod_rpow fun j => rpow_nonneg (b0 i j) _,
      prod_rpow fun j => rpow_nonneg (b0 i j) _, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [← rpow_mul (b0 i j), ← rpow_mul (b0 i j)]
    by_cases hj : p i j = 0
    · rw [hj, z j hj, z' j hj]; simp
    · have : 0 < w i j / p i j := lt_of_le_of_ne (b0 i j) (div_ne_zero (hw.2 i j hj) hj).symm
      rw [← rpow_add this, mix j]
      congr 1
      ring
  have m := geom_mean_le_arith_mean2_weighted s0.le (sub_pos.mpr s1).le X0 X0' (by ring)
  rw [g]
  calc 2 * (A * (X ^ s * X' ^ (1 - s))) ≤ 2 * (A * (s * X + (1 - s) * X')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m A0) zero_le_two
    _ = s * (2 * (A * X)) + (1 - s) * (2 * (A * X')) := by ring
    _ ≤ s * (2 ^ Fintype.card ι * total (reweight p q w i)) +
        (1 - s) * (2 ^ Fintype.card ι * total (reweight p q' w i)) :=
      add_le_add (mul_le_mul_of_nonneg_left a s0.le)
        (mul_le_mul_of_nonneg_left a' (sub_pos.mpr s1).le)
    _ = 2 ^ Fintype.card ι *
        (s * total (reweight p q w i) + (1 - s) * total (reweight p q' w i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left t (by positivity)

/-! ### Merging two rows -/

/-- Rows `a` and `b`, which fill column `c`, become one row without column `c`. -/
def merge (p : ι → J → ℝ) (a b : ι) (c : J) : {i // i ≠ b} → J → ℝ := fun i j =>
  if j = c then 0 else if i.1 = a then p a j + p b j else p i j

/-- The weights for the merged rows: one of the rows uses column `c`. -/
def mergeWeight (w : ι → J → ℝ) (a b : ι) (c : J) : {i // i ≠ b} → J → ℝ := fun i j =>
  if j = c then 0 else if i.1 = a then w a c * w b j + w b c * w a j else w i j

theorem total_merge_le {w : ι → J → ℝ} (hw : ∀ i j, 0 ≤ w i j) {a b : ι} (hab : a ≠ b) (c : J) :
    total (mergeWeight w a b c) ≤ total w := by
  let a' : {i // i ≠ b} := ⟨a, hab⟩
  -- the choice on all rows: `s` tells which of the two rows uses column `c`
  let ext : ({i // i ≠ b} → J) → Bool → ι → J := fun f s i =>
    if h : i = b then (if s then f a' else c) else if i = a then (if s then c else f a')
      else f ⟨i, h⟩
  have key : ∀ f : {i // i ≠ b} → J, ∏ i, mergeWeight w a b c i (f i) ≤
      if ∀ i, f i ≠ c then ∑ s : Bool, ∏ i, w i (ext f s i) else 0 := by
    intro f
    by_cases hf : ∀ i, f i ≠ c
    · rw [ite_eq_left hf]
      have split : ∀ g : ι → ℝ, ∏ i, g i = g b * (g a * ∏ i ∈ univ.erase a', g i.1) := by
        intro g
        rw [mul_prod_erase univ (fun i : {i // i ≠ b} => g i.1) (mem_univ a'),
          ← mul_prod_erase univ g (mem_univ b)]
        congr 1
        exact (prod_subtype (univ.erase b) (by simp) g)
      rw [Fintype.sum_bool, split, split, ← mul_prod_erase univ _ (mem_univ a')]
      have rest : ∀ s, ∏ i ∈ univ.erase a', w i.1 (ext f s i.1) =
          ∏ i ∈ univ.erase a', mergeWeight w a b c i (f i) := fun s => by
        refine prod_congr rfl fun i hi => ?_
        have h1 : i.1 ≠ a := fun h => ne_of_mem_erase hi (Subtype.ext h)
        simp only [ext, mergeWeight, i.2, h1, hf i, dite_false, ite_false]
      rw [rest, rest]
      have e1 : ext f true b = f a' := by simp [ext]
      have e2 : ext f true a = c := by simp [ext, hab]
      have e3 : ext f false b = c := by simp [ext]
      have e4 : ext f false a = f a' := by simp [ext, hab]
      have e5 : mergeWeight w a b c a' (f a') = w a c * w b (f a') + w b c * w a (f a') := by
        simp [mergeWeight, a', hf a']
      rw [e1, e2, e3, e4, e5]
      exact le_of_eq (by ring)
    · rw [ite_eq_right hf]
      push Not at hf
      obtain ⟨i, hi⟩ := hf
      exact (prod_eq_zero (mem_univ i) (by simp [mergeWeight, hi])).le
  rw [total, total]
  refine (sum_le_sum fun f _ => key f).trans ?_
  rw [← sum_filter, ← sum_product' (f := fun f s => ∏ i, w i (ext f s i))]
  have inj : Set.InjOn (fun q : ({i // i ≠ b} → J) × Bool => ext q.1 q.2)
      (((univ.filter fun f : {i // i ≠ b} → J => Function.Injective f).filter
        fun f => ∀ i, f i ≠ c) ×ˢ (univ : Finset Bool) : Finset _) := by
    rintro ⟨f, s⟩ hf ⟨g, t⟩ hg h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true] at hf hg
    have hb := congrFun h b
    have ha := congrFun h a
    have ho : ∀ i : {i // i ≠ b}, i.1 ≠ a → f i = g i := fun i hi => by
      simpa [ext, i.2, hi] using congrFun h i.1
    have hst : s = t ∧ f a' = g a' := by
      cases s <;> cases t <;> simp [ext, hab] at ha hb
      · exact ⟨rfl, ha⟩
      · exact absurd hb.symm (hg.2 _)
      · exact absurd hb (hf.2 _)
      · exact ⟨rfl, hb⟩
    refine Prod.ext (funext fun i => ?_) hst.1
    by_cases hi : i.1 = a
    · have : i = a' := Subtype.ext hi
      rw [this]; exact hst.2
    · exact ho i hi
  refine (le_of_eq (Eq.trans ?_ (sum_image (f := fun g : ι → J => ∏ i, w i (g i)) inj).symm)).trans ?_
  · congr!
  refine sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) fun g _ _ => prod_nonneg fun i _ => hw i _
  obtain ⟨⟨f, s⟩, hf, rfl⟩ := mem_image.mp hg
  simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hf ⊢
  -- one of the two rows uses column `c`, all others use `f`
  let pr : ι → {i // i ≠ b} := fun i => if h : i = b then a' else ⟨i, h⟩
  let r : ι := if s then a else b
  have tr : ∀ i, (i = r ∧ ext f s i = c) ∨ (i ≠ r ∧ ext f s i = f (pr i)) := by
    intro i
    by_cases h1 : i = b
    · rw [h1]
      cases s
      · left; simp [ext, r]
      · right; simp [ext, r, pr, hab.symm]
    · by_cases h2 : i = a
      · rw [h2]
        cases s
        · right; simp [ext, r, pr, hab, a']
        · left; simp [ext, r, hab]
      · right
        cases s <;> simp [ext, r, pr, h1, h2]
  have hpr : ∀ i j, i ≠ r → j ≠ r → pr i = pr j → i = j := by
    intro i j hi hj h
    have h' := congrArg Subtype.val h
    by_cases h1 : i = b <;> by_cases h2 : j = b
    · rw [h1, h2]
    · have e : a = j := by simpa [pr, h1, h2, a'] using h'
      cases s
      · exact absurd h1 hi
      · exact absurd e.symm hj
    · have e : i = a := by simpa [pr, h1, h2, a'] using h'
      cases s
      · exact absurd h2 hj
      · exact absurd e hi
    · simpa [pr, h1, h2] using h'
  intro i j hij
  rcases tr i with ⟨hi, ei⟩ | ⟨hi, ei⟩ <;> rcases tr j with ⟨hj, ej⟩ | ⟨hj, ej⟩
  · rw [hi, hj]
  · exact absurd (ej.symm.trans (hij.symm.trans ei)) (hf.2 _)
  · exact absurd (ei.symm.trans (hij.trans ej)) (hf.2 _)
  · exact hpr i j hi hj (hf.1 (ei.symm.trans (hij.trans ej)))

/-- `u ^ u * v ^ v ≥ 1 / 2` if `u + v = 1`. -/
theorem half_le_rpow {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u + v = 1) :
    1 / 2 ≤ u ^ u * v ^ v := by
  have h1 := geom_mean_le_arith_mean2_weighted hu.le hv.le (inv_nonneg.mpr hu.le)
    (inv_nonneg.mpr hv.le) h
  rw [mul_inv_cancel₀ hu.ne', mul_inv_cancel₀ hv.ne', inv_rpow hu.le, inv_rpow hv.le,
    ← mul_inv] at h1
  have h2 : 0 < u ^ u * v ^ v := mul_pos (rpow_pos_of_pos hu _) (rpow_pos_of_pos hv _)
  rw [inv_le_comm₀ h2 (by norm_num)] at h1
  linarith

/-- The inequality of the means for one merged entry. -/
theorem merge_entry {x y p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpx : p ≠ 0 → x ≠ 0) (hqy : q ≠ 0 → y ≠ 0) :
    (x / p) ^ p * (y / q) ^ q ≤ ((x + y) / (p + q)) ^ (p + q) := by
  rcases hp.eq_or_lt with rfl | p0
  · rcases hq.eq_or_lt with rfl | q0
    · simp
    · simp only [rpow_zero, one_mul, zero_add]
      exact rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by linarith) hq) hq
  rcases hq.eq_or_lt with rfl | q0
  · simp only [rpow_zero, mul_one, add_zero]
    exact rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by linarith) hp) hp
  have s0 : 0 < p + q := by linarith
  have h := geom_mean_le_arith_mean2_weighted (div_nonneg hp s0.le) (div_nonneg hq s0.le)
    (div_nonneg hx hp) (div_nonneg hy hq) (by field_simp)
  have e : p / (p + q) * (x / p) + q / (p + q) * (y / q) = (x + y) / (p + q) := by field_simp
  rw [e] at h
  have h2 := rpow_le_rpow (by positivity) h s0.le
  rwa [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
    ← rpow_mul (by positivity), div_mul_cancel₀ _ s0.ne', div_mul_cancel₀ _ s0.ne'] at h2

theorem bound_merge {p : ι → J → ℝ} (hp : ∀ i j, 0 ≤ p i j) (row : ∀ i, ∑ j, p i j = 1) {a b : ι}
    (hab : a ≠ b) {c : J} (ha : 0 < p a c) (hb : 0 < p b c) (hc : p a c + p b c = 1)
    (hz : ∀ i, i ≠ a → i ≠ b → p i c = 0) (h : Bound (merge p a b c)) : Bound p := by
  intro w hw
  let a' : {i // i ≠ b} := ⟨a, hab⟩
  have wa : 0 < w a c := lt_of_le_of_ne (hw.1 a c) (hw.2 a c ha.ne').symm
  have wb : 0 < w b c := lt_of_le_of_ne (hw.1 b c) (hw.2 b c hb.ne').symm
  have hadm : Adm (merge p a b c) (mergeWeight w a b c) := by
    refine ⟨fun i j => ?_, fun i j hij => ?_⟩
    · simp only [mergeWeight]
      split_ifs
      · exact le_rfl
      · exact add_nonneg (mul_nonneg wa.le (hw.1 _ _)) (mul_nonneg wb.le (hw.1 _ _))
      · exact hw.1 _ _
    · simp only [merge, mergeWeight] at hij ⊢
      split_ifs at hij ⊢ with h1 h2
      · exact absurd rfl hij
      · have h3 := mul_nonneg wa.le (hw.1 b j)
        have h4 := mul_nonneg wb.le (hw.1 a j)
        by_cases h5 : p a j = 0
        · have h6 : p b j ≠ 0 := fun h6 => hij (by rw [h5, h6, add_zero])
          have := lt_of_le_of_ne h3 (mul_ne_zero wa.ne' (hw.2 b j h6)).symm
          exact (by linarith : 0 < w a c * w b j + w b c * w a j).ne'
        · have := lt_of_le_of_ne h4 (mul_ne_zero wb.ne' (hw.2 a j h5)).symm
          exact (by linarith : 0 < w a c * w b j + w b c * w a j).ne'
      · exact hw.2 _ _ hij
  have h1 := h _ hadm
  have h2 := total_merge_le hw.1 hab c
  have hcard : Fintype.card ι = Fintype.card {i // i ≠ b} + 1 := by
    have h3 := Fintype.card_subtype_compl fun i => i = b
    have h4 : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨b⟩
    simp only [Fintype.card_subtype_eq] at h3
    change _ = Fintype.card {i // ¬i = b} + 1
    omega
  have b0 : ∀ i j, 0 ≤ (w i j / p i j) ^ p i j := fun i j =>
    rpow_nonneg (div_nonneg (hw.1 i j) (hp i j)) _
  -- the rows `a` and `b` without column `c`
  have rowsum : ∀ i, ∑ j ∈ univ.erase c, p i j = 1 - p i c := fun i => by
    rw [← row i, ← add_sum_erase univ (p i) (mem_univ c)]; ring
  have merged : w a c ^ p a c * w b c ^ p b c *
      ((∏ j ∈ univ.erase c, (w a j / p a j) ^ p a j) *
        ∏ j ∈ univ.erase c, (w b j / p b j) ^ p b j) ≤
      ∏ j, (mergeWeight w a b c a' j / merge p a b c a' j) ^ merge p a b c a' j := by
    rw [← mul_prod_erase univ _ (mem_univ c)]
    have e0 : (mergeWeight w a b c a' c / merge p a b c a' c) ^ merge p a b c a' c = 1 := by
      simp [merge]
    rw [e0, one_mul]
    have ea : w a c ^ p a c = ∏ j ∈ univ.erase c, w a c ^ p b j := by
      rw [← rpow_sum_of_pos wa, rowsum]; congr 1; linarith
    have eb : w b c ^ p b c = ∏ j ∈ univ.erase c, w b c ^ p a j := by
      rw [← rpow_sum_of_pos wb, rowsum]; congr 1; linarith
    rw [ea, eb, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun j _ => ?_) fun j hj => ?_
    · exact mul_nonneg (mul_nonneg (rpow_nonneg wa.le _) (rpow_nonneg wb.le _))
        (mul_nonneg (b0 a j) (b0 b j))
    · have hj' : j ≠ c := ne_of_mem_erase hj
      have e1 : merge p a b c a' j = p b j + p a j := by simp [merge, a', hj', add_comm]
      have e2 : mergeWeight w a b c a' j = w a c * w b j + w b c * w a j := by
        simp [mergeWeight, a', hj']
      rw [e1, e2]
      refine le_trans (le_of_eq ?_) (merge_entry (mul_nonneg wa.le (hw.1 b j))
        (mul_nonneg wb.le (hw.1 a j)) (hp b j) (hp a j)
        (fun h => mul_ne_zero wa.ne' (hw.2 b j h)) fun h => mul_ne_zero wb.ne' (hw.2 a j h))
      rw [mul_div_assoc, mul_div_assoc, mul_rpow wa.le (div_nonneg (hw.1 _ _) (hp _ _)),
        mul_rpow wb.le (div_nonneg (hw.1 _ _) (hp _ _))]
      ring
  have others : ∀ i ∈ univ.erase a', ∏ j, (w i.1 j / p i.1 j) ^ p i.1 j =
      ∏ j, (mergeWeight w a b c i j / merge p a b c i j) ^ merge p a b c i j := by
    intro i hi
    have hia : i.1 ≠ a := fun h => ne_of_mem_erase hi (Subtype.ext h)
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j = c
    · subst hj
      simp [merge, hz i.1 hia i.2]
    · simp [merge, mergeWeight, hj, hia]
  have hhalf := half_le_rpow ha hb hc
  have pos : 0 < p a c ^ p a c * p b c ^ p b c :=
    mul_pos (rpow_pos_of_pos ha _) (rpow_pos_of_pos hb _)
  set O := ∏ i ∈ univ.erase a', ∏ j, (w i.1 j / p i.1 j) ^ p i.1 j with hO
  have O0 : 0 ≤ O := prod_nonneg fun i _ => prod_nonneg fun j _ => b0 _ _
  set M := w a c ^ p a c * w b c ^ p b c *
      ((∏ j ∈ univ.erase c, (w a j / p a j) ^ p a j) *
        ∏ j ∈ univ.erase c, (w b j / p b j) ^ p b j) with hM
  have M0 : 0 ≤ M := mul_nonneg (mul_nonneg (rpow_nonneg wa.le _) (rpow_nonneg wb.le _))
    (mul_nonneg (prod_nonneg fun j _ => b0 _ _) (prod_nonneg fun j _ => b0 _ _))
  have g1 : geo w p * (p a c ^ p a c * p b c ^ p b c) = M * O := by
    have split : geo w p = (∏ j, (w b j / p b j) ^ p b j) *
        ((∏ j, (w a j / p a j) ^ p a j) * O) := by
      rw [hO, mul_prod_erase univ
        (fun i : {i // i ≠ b} => ∏ j, (w i.1 j / p i.1 j) ^ p i.1 j) (mem_univ a'),
        geo, ← mul_prod_erase univ _ (mem_univ b)]
      congr 1
      exact prod_subtype (univ.erase b) (by simp) _
    rw [split, ← mul_prod_erase univ (fun j => (w b j / p b j) ^ p b j) (mem_univ c),
      ← mul_prod_erase univ (fun j => (w a j / p a j) ^ p a j) (mem_univ c),
      div_rpow wa.le ha.le, div_rpow wb.le hb.le, hM]
    have := (rpow_pos_of_pos ha (p a c)).ne'
    have := (rpow_pos_of_pos hb (p b c)).ne'
    field_simp
  have g2 : M * O ≤ geo (mergeWeight w a b c) (merge p a b c) := by
    rw [geo, ← mul_prod_erase univ _ (mem_univ a'), ← prod_congr rfl others]
    exact mul_le_mul_of_nonneg_right merged O0
  have g0 : 0 ≤ geo w p := prod_nonneg fun i _ => prod_nonneg fun j _ => b0 _ _
  have g3 : geo w p * (1 / 2) ≤ M * O := g1 ▸ mul_le_mul_of_nonneg_left hhalf g0
  rw [hcard, pow_succ]
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card {i // i ≠ b})
  linarith

end WeightedClasses

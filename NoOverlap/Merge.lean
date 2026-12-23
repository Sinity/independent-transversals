module

public import NoOverlap.LowerBound

@[expose] public section

/-!
# Merging two rows

Let the resource `j` have slots only in the rows `i` and `k`. Keeping only some of the choices, one
can merge these two rows into one, and the count does not grow (`merge_light`, `merge_heavy`).
Both follow from `two_rows_le`. For a system of only two rows, `cnt_pair` is an exact formula.
-/

noncomputable section
open Classical Finset
namespace NoOverlap

variable {ι κ : Type*} [Fintype κ] {x : ι → κ → ℝ} {r : ι → ℝ}

omit [Fintype κ] in
theorem cnt_single (i : ι) (T : Finset κ) : cnt x r {i} T = r i + ∑ l ∈ T, x i l := by
  rw [cnt_row (mem_singleton_self i)]
  simp [cnt_empty]

/-- The count of two rows. -/
theorem cnt_pair {i k : ι} (hik : i ≠ k) :
    cnt x r {i, k} univ =
      (r i + ∑ l, x i l) * (r k + ∑ l, x k l) - ∑ l, x i l * x k l := by
  have e : ({i, k} : Finset ι).erase i = {k} := by
    rw [erase_insert (by simpa using hik)]
  have h : ∀ l, x i l * cnt x r {k} (univ.erase l) =
      x i l * (r k + ∑ l, x k l) - x i l * x k l := fun l => by
    rw [cnt_single, ← add_sum_erase univ (fun l => x k l) (mem_univ l)]
    ring
  rw [cnt_row (mem_insert_self i _), e]
  simp only [h]
  rw [cnt_single, sum_sub_distrib, ← sum_mul]
  ring

/-- The choices that take the slots of resource `j` or the private parts in at least one of the
rows `i` and `k`. -/
theorem two_rows_le {S : Finset ι} {i k : ι} {j : κ} (hi : i ∈ S) (hk : k ∈ S) (hik : i ≠ k)
    (hx : ∀ i j, 0 ≤ x i j) (hr : ∀ i, 0 ≤ r i) (hj : ∀ l ∈ S, l ≠ i → l ≠ k → x l j = 0) :
    (r i + x i j) * (∑ l ∈ univ.erase j, x k l * cnt x r ((S.erase i).erase k) (univ.erase l)) +
      (r k + x k j) * (∑ l ∈ univ.erase j, x i l * cnt x r ((S.erase i).erase k) (univ.erase l)) +
      ((r i + x i j) * (r k + x k j) - x i j * x k j) * cnt x r ((S.erase i).erase k) univ ≤
        cnt x r S univ := by
  set A := cnt x r ((S.erase i).erase k) with hA
  have A0 : ∀ T, 0 ≤ A T := cnt_nonneg hx hr _
  have hkS : k ∈ S.erase i := mem_erase.mpr ⟨hik.symm, hk⟩
  have skip : ∀ T, j ∈ T → A (T.erase j) = A T := fun T hT =>
    cnt_erase (fun l hl => by
      rw [mem_erase, mem_erase] at hl
      exact hj l hl.2.2 hl.2.1 hl.1) hT
  have e1 : cnt x r (S.erase i) univ =
      (r k + x k j) * A univ + ∑ l ∈ univ.erase j, x k l * A (univ.erase l) := by
    rw [cnt_row hkS, ← add_sum_erase univ _ (mem_univ j), ← hA, skip _ (mem_univ j)]
    ring
  have e2 : cnt x r (S.erase i) (univ.erase j) =
      r k * A univ + ∑ l ∈ univ.erase j, x k l * A (univ.erase l) := by
    rw [cnt_row hkS, ← hA, skip _ (mem_univ j)]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    rw [erase_right_comm, skip _ (mem_erase.mpr ⟨(ne_of_mem_erase hl).symm, mem_univ j⟩)]
  have e3 : ∀ l ∈ univ.erase j,
      (r k + x k j) * A (univ.erase l) ≤ cnt x r (S.erase i) (univ.erase l) := by
    intro l hl
    have hjl : j ∈ univ.erase l := mem_erase.mpr ⟨(ne_of_mem_erase hl).symm, mem_univ j⟩
    rw [cnt_row hkS, ← hA, ← add_sum_erase _ _ hjl, skip _ hjl]
    have : 0 ≤ ∑ l' ∈ (univ.erase l).erase j, x k l' * A ((univ.erase l).erase l') :=
      sum_nonneg fun l' _ => mul_nonneg (hx _ _) (A0 _)
    linarith
  have e4 : (r k + x k j) * ∑ l ∈ univ.erase j, x i l * A (univ.erase l) ≤
      ∑ l ∈ univ.erase j, x i l * cnt x r (S.erase i) (univ.erase l) := by
    rw [mul_sum]
    refine sum_le_sum fun l hl => ?_
    have := mul_le_mul_of_nonneg_left (e3 l hl) (hx i l)
    linarith
  rw [cnt_row hi, ← add_sum_erase univ _ (mem_univ j), e1, e2]
  linarith

/-- Replacing row `k` after row `i` is deleted. -/
theorem cnt_update {S : Finset ι} {i k : ι} (hk : k ∈ S) (hik : i ≠ k) (v : κ → ℝ) (ρ : ℝ) :
    cnt (Function.update x k v) (Function.update r k ρ) (S.erase i) univ =
      ρ * cnt x r ((S.erase i).erase k) univ +
        ∑ l, v l * cnt x r ((S.erase i).erase k) (univ.erase l) := by
  have h : ∀ T, cnt (Function.update x k v) (Function.update r k ρ) ((S.erase i).erase k) T =
      cnt x r ((S.erase i).erase k) T := fun T =>
    cnt_congr _ _ (fun l hl _ _ => by rw [Function.update_of_ne (ne_of_mem_erase hl)])
      fun l hl => Function.update_of_ne (ne_of_mem_erase hl) _ _
  rw [cnt_row (mem_erase.mpr ⟨hik.symm, hk⟩)]
  simp only [Function.update_self, h]

/-- The slots of the merged row, if exactly one of the two slots of `j` is used. -/
def lightRow (x : ι → κ → ℝ) (i k : ι) (j l : κ) : ℝ :=
  if l = j then 0 else x i j * x k l + x k j * x i l

/-- The slots of the merged row, if at least one of the two slots of `j` is used. -/
def heavyRow (x : ι → κ → ℝ) (i k : ι) (j l : κ) : ℝ :=
  if l = j then 0 else x i l + x k l

omit [Fintype κ] in
theorem lightRow_nonneg (hx : ∀ i j, 0 ≤ x i j) (i k : ι) (j l : κ) : 0 ≤ lightRow x i k j l := by
  unfold lightRow
  split_ifs
  exacts [le_rfl, add_nonneg (mul_nonneg (hx _ _) (hx _ _)) (mul_nonneg (hx _ _) (hx _ _))]

omit [Fintype κ] in
theorem heavyRow_nonneg (hx : ∀ i j, 0 ≤ x i j) (i k : ι) (j l : κ) : 0 ≤ heavyRow x i k j l := by
  unfold heavyRow
  split_ifs
  exacts [le_rfl, add_nonneg (hx _ _) (hx _ _)]

/-- A sum over all resources except `j`. -/
theorem sum_except (j : κ) (f : κ → ℝ) :
    ∑ l, (if l = j then 0 else f l) = ∑ l, f l - f j := by
  rw [← add_sum_erase univ f (mem_univ j), ← add_sum_erase univ _ (mem_univ j), ite_eq_left rfl,
    sum_congr rfl fun l hl => ite_eq_right (ne_of_mem_erase hl)]
  ring

theorem sum_lightRow (x : ι → κ → ℝ) (i k : ι) (j : κ) :
    ∑ l, lightRow x i k j l = x i j * ∑ l, x k l + x k j * ∑ l, x i l - 2 * (x i j * x k j) := by
  unfold lightRow
  rw [sum_except, sum_add_distrib, ← mul_sum, ← mul_sum]
  ring

theorem sum_heavyRow (x : ι → κ → ℝ) (i k : ι) (j : κ) :
    ∑ l, heavyRow x i k j l = ∑ l, x i l + ∑ l, x k l - (x i j + x k j) := by
  unfold heavyRow
  rw [sum_except, sum_add_distrib]

section
variable {S : Finset ι} {i k : ι} {j : κ} (hi : i ∈ S) (hk : k ∈ S) (hik : i ≠ k)
  (hx : ∀ i j, 0 ≤ x i j) (hr : ∀ i, 0 ≤ r i) (hj : ∀ l ∈ S, l ≠ i → l ≠ k → x l j = 0)
include hi hk hik hx hr hj

/-- **Merging, with exactly one of the two slots of `j`.** -/
theorem merge_light :
    cnt (Function.update x k (lightRow x i k j))
      (Function.update r k (x i j * r k + x k j * r i)) (S.erase i) univ ≤ cnt x r S univ := by
  refine le_trans (le_of_eq_of_le (cnt_update hk hik _ _) ?_) (two_rows_le hi hk hik hx hr hj)
  set A := cnt x r ((S.erase i).erase k)
  have A0 : ∀ T, 0 ≤ A T := cnt_nonneg hx hr _
  have e : ∑ l, lightRow x i k j l * A (univ.erase l) =
      x i j * ∑ l ∈ univ.erase j, x k l * A (univ.erase l) +
        x k j * ∑ l ∈ univ.erase j, x i l * A (univ.erase l) := by
    rw [← add_sum_erase univ _ (mem_univ j), mul_sum, mul_sum, ← sum_add_distrib, lightRow,
      ite_eq_left rfl, zero_mul, zero_add]
    refine sum_congr rfl fun l hl => ?_
    rw [lightRow, ite_eq_right (ne_of_mem_erase hl)]
    ring
  have h1 : 0 ≤ ∑ l ∈ univ.erase j, x k l * A (univ.erase l) :=
    sum_nonneg fun l _ => mul_nonneg (hx _ _) (A0 _)
  have h2 : 0 ≤ ∑ l ∈ univ.erase j, x i l * A (univ.erase l) :=
    sum_nonneg fun l _ => mul_nonneg (hx _ _) (A0 _)
  have h3 := mul_nonneg (mul_nonneg (hr i) (hr k)) (A0 univ)
  have h4 := mul_nonneg (hr i) h1
  have h5 := mul_nonneg (hr k) h2
  rw [e]
  linarith

/-- **Merging, with at least one of two special slots.** The rows `i` and `k` have special slots of
mass `μ`, and the pair of them has mass `μ ^ 2 - μ`. In the system this is a resource with two slots
of mass `c`, where `c ^ 2 = μ`, and a private mass at least `μ - c`. -/
theorem merge_heavy {c μ : ℝ} (hc : c ^ 2 = μ) (hci : x i j = c) (hck : x k j = c)
    (h1 : μ - c ≤ r i) (h2 : μ - c ≤ r k) :
    μ * cnt (Function.update x k (heavyRow x i k j))
      (Function.update r k ((r i + c - μ) + (r k + c - μ) + (μ - 1))) (S.erase i) univ ≤
        cnt x r S univ := by
  refine le_trans (le_of_eq_of_le (congrArg (μ * ·) (cnt_update hk hik _ _)) ?_)
    (two_rows_le hi hk hik hx hr hj)
  set A := cnt x r ((S.erase i).erase k)
  have A0 : ∀ T, 0 ≤ A T := cnt_nonneg hx hr _
  have e : ∑ l, heavyRow x i k j l * A (univ.erase l) =
      ∑ l ∈ univ.erase j, x k l * A (univ.erase l) +
        ∑ l ∈ univ.erase j, x i l * A (univ.erase l) := by
    rw [← add_sum_erase univ _ (mem_univ j), ← sum_add_distrib, heavyRow, ite_eq_left rfl,
      zero_mul, zero_add]
    refine sum_congr rfl fun l hl => ?_
    rw [heavyRow, ite_eq_right (ne_of_mem_erase hl)]
    ring
  have h3 : 0 ≤ ∑ l ∈ univ.erase j, x k l * A (univ.erase l) :=
    sum_nonneg fun l _ => mul_nonneg (hx _ _) (A0 _)
  have h4 : 0 ≤ ∑ l ∈ univ.erase j, x i l * A (univ.erase l) :=
    sum_nonneg fun l _ => mul_nonneg (hx _ _) (A0 _)
  have p1 : 0 ≤ r i + c - μ := by linarith
  have p2 : 0 ≤ r k + c - μ := by linarith
  have h5 := mul_nonneg (mul_nonneg p1 p2) (A0 univ)
  have h6 := mul_nonneg p1 h3
  have h7 := mul_nonneg p2 h4
  simp only [e, hci, hck]
  subst hc
  linarith

end

end NoOverlap

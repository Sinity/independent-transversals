module

public import NoOverlap.Structure
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

@[expose] public section

/-!
# Counting row by row

`total G d S U` is the normalised number of choices in the rows `S` without conflict, in which the
colours of the wide labels belong to `U`. Deleting a row gives a recursion (`total_row`), in which
the other labels enter only through the number `edges i k` of conflicts between two rows.
-/

noncomputable section
open Classical Finset
namespace NoOverlap

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- The number of wide labels of row `i` with colour `c`. -/
def wide (G : SimpleGraph (Σ r, L r)) (i : R) (c : Set (Σ r, L r)) : ℝ :=
  ∑ a : L i, if Wide G ⟨i, a⟩ ∧ color G ⟨i, a⟩ = c then 1 else 0

/-- The number of edges from labels of row `i` that are not wide to row `k`. -/
def edges (G : SimpleGraph (Σ r, L r)) (i k : R) : ℝ :=
  ∑ a : L i, ∑ b : L k, if ¬Wide G ⟨i, a⟩ ∧ Cross G ⟨i, a⟩ ⟨k, b⟩ then 1 else 0

/-- No conflict in the rows `S`, and only colours from `U`. -/
def Good (G : SimpleGraph (Σ r, L r)) (S : Finset R) (U : Finset (Set (Σ r, L r)))
    (x : ∀ r, L r) : Prop :=
  (∀ i ∈ S, ∀ k ∈ S, ¬Cross G ⟨i, x i⟩ ⟨k, x k⟩) ∧
    ∀ i ∈ S, Wide G ⟨i, x i⟩ → color G ⟨i, x i⟩ ∈ U

/-- The number of good choices, in all rows. -/
def num (G : SimpleGraph (Σ r, L r)) (S : Finset R) (U : Finset (Set (Σ r, L r))) : ℝ :=
  ∑ x : ∀ r, L r, if Good G S U x then 1 else 0

variable {G : SimpleGraph (Σ r, L r)} {S : Finset R} {U : Finset (Set (Σ r, L r))}

/-- Choosing row `i` again. -/
theorem sum_update (i : R) (f : (∀ r, L r) → ℝ) :
    ∑ a : L i, ∑ x, f (Function.update x i a) = Fintype.card (L i) * ∑ x, f x := by
  let e : (∀ r, L r) × L i → (∀ r, L r) × L i := fun z => (Function.update z.1 i z.2, z.1 i)
  have he : Function.Involutive e := by
    rintro ⟨x, a⟩
    simp [e]
  have h := Equiv.sum_comp he.toPerm fun z : (∀ r, L r) × L i => f z.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [sum_comm]
  refine h.trans ?_
  simp [sum_const, nsmul_eq_mul, mul_sum, card_univ]

omit [Fintype R] [∀ r, Fintype (L r)] in
theorem good_update {i : R} (hi : i ∈ S) (x : ∀ r, L r) (a : L i) :
    Good G S U (Function.update x i a) ↔ Good G (S.erase i) U x ∧
      (∀ k ∈ S.erase i, ¬Cross G ⟨i, a⟩ ⟨k, x k⟩) ∧ (Wide G ⟨i, a⟩ → color G ⟨i, a⟩ ∈ U) := by
  have e : ∀ k ∈ S.erase i, Function.update x i a k = x k := fun k hk =>
    Function.update_of_ne (ne_of_mem_erase hk) _ _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun k hk l hl => ?_, fun k hk => ?_⟩, fun k hk => ?_, ?_⟩
    · have := h1 k (mem_of_mem_erase hk) l (mem_of_mem_erase hl)
      rwa [e k hk, e l hl] at this
    · have := h2 k (mem_of_mem_erase hk)
      rwa [e k hk] at this
    · have := h1 i hi k (mem_of_mem_erase hk)
      rwa [e k hk, Function.update_self] at this
    · have := h2 i hi
      rwa [Function.update_self] at this
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun k hk l hl => ?_, fun k hk => ?_⟩
    · by_cases k1 : k = i
      · subst k1
        by_cases l1 : l = k
        · subst l1; exact fun h => h.1 rfl
        · have hl' := mem_erase.mpr ⟨l1, hl⟩
          rw [e l hl', Function.update_self]
          exact h3 l hl'
      · have hk' := mem_erase.mpr ⟨k1, hk⟩
        by_cases l1 : l = i
        · subst l1
          rw [e k hk', Function.update_self]
          exact fun h => h3 k hk' h.symm
        · have hl' := mem_erase.mpr ⟨l1, hl⟩
          rw [e k hk', e l hl']
          exact h1 k hk' l hl'
    · by_cases k1 : k = i
      · subst k1; rw [Function.update_self]; exact h4
      · have hk' := mem_erase.mpr ⟨k1, hk⟩
        rw [e k hk']
        exact h2 k hk'

/-- Choosing a wide label removes its colour. -/
theorem num_wide (hG : Closed G) {i : R} (hi : i ∈ S) {a : L i} (ha : Wide G ⟨i, a⟩) :
    ∑ x, (if Good G S U (Function.update x i a) then (1 : ℝ) else 0) =
      if color G ⟨i, a⟩ ∈ U then num G (S.erase i) (U.erase (color G ⟨i, a⟩)) else 0 := by
  by_cases hU : color G ⟨i, a⟩ ∈ U
  · rw [ite_eq_left hU, num]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    rw [good_update hi, eq_iff_iff]
    have h : ∀ k ∈ S.erase i, (Cross G ⟨i, a⟩ ⟨k, x k⟩ ↔
        Wide G ⟨k, x k⟩ ∧ color G ⟨k, x k⟩ = color G ⟨i, a⟩) := fun k hk =>
      cross_iff hG ha (ne_of_mem_erase hk).symm
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, _⟩
      exact ⟨h1, fun k hk hw =>
        mem_erase.mpr ⟨fun hc => h3 k hk ((h k hk).mpr ⟨hw, hc⟩), h2 k hk hw⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun k hk hw => mem_of_mem_erase (h2 k hk hw)⟩, fun k hk hc =>
        ne_of_mem_erase (h2 k hk ((h k hk).mp hc).1) ((h k hk).mp hc).2, fun _ => hU⟩
  · rw [ite_eq_right hU]
    refine sum_eq_zero fun x _ => ite_eq_right fun h => hU ?_
    exact ((good_update hi x a).mp h).2.2 ha

/-- A label that is not wide has conflicts with at most one row. -/
theorem num_narrow {i : R} (hi : i ∈ S) {a : L i} (ha : ¬Wide G ⟨i, a⟩) :
    ∑ x, (if Good G S U (Function.update x i a) then (1 : ℝ) else 0) =
      num G (S.erase i) U - ∑ k ∈ S.erase i, ∑ x,
        if Good G (S.erase i) U x ∧ Cross G ⟨i, a⟩ ⟨k, x k⟩ then 1 else 0 := by
  rw [sum_comm, num, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : Good G (S.erase i) U x
  · by_cases h : ∃ k ∈ S.erase i, Cross G ⟨i, a⟩ ⟨k, x k⟩
    · obtain ⟨k, hk, hc⟩ := h
      rw [ite_eq_right fun h => ((good_update hi x a).mp h).2.1 k hk hc, ite_eq_left hx,
        sum_eq_single_of_mem k hk fun l _ hl => ite_eq_right fun h' => hl (row_eq ha h'.2 hc),
        ite_eq_left ⟨hx, hc⟩, sub_self]
    · push Not at h
      rw [ite_eq_left ((good_update hi x a).mpr ⟨hx, h, fun h' => absurd h' ha⟩), ite_eq_left hx,
        sum_eq_zero fun k hk => ite_eq_right fun h' => h k hk h'.2, sub_zero]
  · rw [ite_eq_right fun h => hx ((good_update hi x a).mp h).1, ite_eq_right hx,
      sum_eq_zero fun k _ => ite_eq_right fun h' => hx h'.1, sub_zero]

/-- A conflict between two labels that are not wide leaves the other rows free. -/
theorem num_conflict (hG : Closed G) {i k : R} (hi : i ∉ S) (hk : k ∈ S) {a : L i}
    (ha : ¬Wide G ⟨i, a⟩) :
    Fintype.card (L k) * ∑ x, (if Good G S U x ∧ Cross G ⟨i, a⟩ ⟨k, x k⟩ then (1 : ℝ) else 0) =
      (∑ b : L k, if ¬Wide G ⟨i, a⟩ ∧ Cross G ⟨i, a⟩ ⟨k, b⟩ then 1 else 0) *
        num G (S.erase k) U := by
  rw [← sum_update k, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  by_cases hc : Cross G ⟨i, a⟩ ⟨k, b⟩
  · rw [ite_eq_left ⟨ha, hc⟩, one_mul, num]
    refine sum_congr rfl fun x _ => ?_
    have hb : ¬Wide G ⟨k, b⟩ := fun h => ha (h.cross hG hc.symm)
    congr 1
    rw [Function.update_self, good_update hk, eq_iff_iff]
    refine ⟨fun h => h.1.1, fun h => ⟨⟨h, fun l hl hcl => ?_, fun h' => absurd h' hb⟩, hc⟩⟩
    have : i = l := row_eq hb hc.symm hcl
    exact hi (this ▸ mem_of_mem_erase hl)
  · rw [ite_eq_right fun h => hc h.2, zero_mul]
    refine sum_eq_zero fun x _ => ite_eq_right fun h => hc ?_
    have := h.2
    rwa [Function.update_self] at this

omit [Fintype R] in
/-- Sums over the wide labels of a row, by colour. -/
theorem sum_wide (G : SimpleGraph (Σ r, L r)) (U : Finset (Set (Σ r, L r))) (i : R)
    (g : Set (Σ r, L r) → ℝ) :
    ∑ c ∈ U, wide G i c * g c =
      ∑ a : L i, if Wide G ⟨i, a⟩ then (if color G ⟨i, a⟩ ∈ U then g (color G ⟨i, a⟩) else 0)
        else 0 := by
  simp only [wide, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : Wide G ⟨i, a⟩
  · simp only [ha, true_and, ite_true, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq]
  · simp [ha]

/-- The normalised number of good choices. -/
def total (G : SimpleGraph (Σ r, L r)) (d : ℕ) (S : Finset R) (U : Finset (Set (Σ r, L r))) : ℝ :=
  2 ^ S.card * num G S U / (2 * d) ^ Fintype.card R

variable {d : ℕ}

theorem total_empty (hd : 0 < d) (rows : ∀ r, Fintype.card (L r) = 2 * d) :
    total G d ∅ U = 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : num G ∅ U = (2 * d) ^ Fintype.card R := by
    have : ∀ x, Good G ∅ U x := fun x => ⟨by simp, by simp⟩
    simp [num, this, rows, card_univ]
  rw [total, h, card_empty, pow_zero, one_mul, div_self (by positivity)]

/-- **Deleting a row.** -/
theorem total_row (hG : Closed G) (hd : 0 < d) (rows : ∀ r, Fintype.card (L r) = 2 * d) {i : R}
    (hi : i ∈ S) :
    total G d S U = (2 - ∑ c, wide G i c / d) * total G d (S.erase i) U +
      ∑ c ∈ U, wide G i c / d * total G d (S.erase i) (U.erase c) -
        ∑ k ∈ S.erase i, edges G i k / d ^ 2 * total G d ((S.erase i).erase k) U := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : ∀ r, (Fintype.card (L r) : ℝ) = 2 * d := fun r => by rw [rows r]; push_cast; ring
  have narrow : ∑ a : L i, (if Wide G ⟨i, a⟩ then (0 : ℝ) else 1) = 2 * d - ∑ c, wide G i c := by
    have h := sum_wide G univ i fun _ => 1
    simp only [mul_one, mem_univ, ite_true] at h
    rw [h, ← hc i, ← card_univ, card_eq_sum_ones]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> norm_num
  have key : 2 * d * num G S U = (2 * d - ∑ c, wide G i c) * num G (S.erase i) U +
      ∑ c ∈ U, wide G i c * num G (S.erase i) (U.erase c) -
        ∑ k ∈ S.erase i, edges G i k * num G ((S.erase i).erase k) U / (2 * d) := by
    have h1 : 2 * d * num G S U = ∑ a : L i,
        ((if Wide G ⟨i, a⟩ then (0 : ℝ) else 1) * num G (S.erase i) U +
          (if Wide G ⟨i, a⟩ then (if color G ⟨i, a⟩ ∈ U then
            num G (S.erase i) (U.erase (color G ⟨i, a⟩)) else 0) else 0) -
          ∑ k ∈ S.erase i, (∑ b : L k, if ¬Wide G ⟨i, a⟩ ∧ Cross G ⟨i, a⟩ ⟨k, b⟩ then 1 else 0) *
            num G ((S.erase i).erase k) U / (2 * d)) := by
      have h0 : 2 * d * num G S U = ∑ a : L i, ∑ x,
          if Good G S U (Function.update x i a) then (1 : ℝ) else 0 := by
        rw [num, ← hc i]
        exact (sum_update i _).symm
      rw [h0]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : Wide G ⟨i, a⟩
      · rw [num_wide hG hi ha]
        simp [ha]
      · rw [num_narrow hi ha]
        simp only [ha, ite_false, one_mul, add_zero, not_false_eq_true, true_and]
        congr 1
        refine sum_congr rfl fun k hk => ?_
        have := num_conflict (U := U) hG (notMem_erase i S) hk ha
        rw [hc k] at this
        simp only [ha, not_false_eq_true, true_and] at this
        rw [eq_div_iff (mul_pos two_pos hd').ne', ← this]
        ring
    rw [h1, sum_sub_distrib, sum_add_distrib, ← sum_mul, narrow,
      sum_wide G U i fun c => num G (S.erase i) (U.erase c)]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [edges, ← sum_div, ← sum_mul]
  have c1 : (S.card) = (S.erase i).card + 1 := (card_erase_add_one hi).symm
  have hk : ∀ k ∈ S.erase i, (S.erase i).card = ((S.erase i).erase k).card + 1 := fun k hk =>
    (card_erase_add_one hk).symm
  have e : total G d S U = 2 ^ (S.erase i).card * (2 * d * num G S U) /
      ((2 * d) ^ Fintype.card R * d) := by
    rw [total, c1, pow_succ]
    field_simp
  rw [e, key, mul_sub, mul_add, sub_div, add_div]
  congr 1
  · congr 1
    · rw [total, ← sum_div]
      field_simp
    · rw [mul_sum, sum_div]
      refine sum_congr rfl fun c _ => ?_
      rw [total]
      field_simp
  · rw [mul_sum, sum_div]
    refine sum_congr rfl fun k h' => ?_
    rw [total, hk k h', pow_succ]
    field_simp

end NoOverlap

module

public import ClearRows.Blocked.Chain
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A good chain can be replaced by a single row

* `Chain.Good.le_value`: the bound for a system with a good chain, if the bound holds for systems
  in which the chain is replaced by one row.
-/

@[expose] public section

namespace ClearRows.Blocked

open Finset

variable {I : Type*} [DecidableEq I] {d : I → ℝ} {W l : I → I → ℝ} {t : Finset I}

/-- The bound for all systems with `n` rows. -/
def Bound (n : ℕ) (I : Type*) [DecidableEq I] : Prop :=
  ∀ (d : I → ℝ) (W l : I → I → ℝ) (s : Finset I), System d W l s → #s = n → ∑ i ∈ s, d i ≤ 2 →
    2 - ∑ i ∈ s, d i ≤ val d l s

lemma _root_.ClearRows.System.changeD {d' : I → ℝ} (h : System d W l t) (h0 : ∀ i ∈ t, 0 ≤ d' i)
    (h2 : ∀ i ∈ t, d' i + ∑ j ∈ t.erase i, W i j ≤ 2) : System d' W l t :=
  ⟨h.symm, h0, h.weight_nonneg, h.nonneg, h.le_mul, h.le_weight, h2⟩

lemma val_raise' (hl : ∀ i j, l i j = l j i) {j : I} {a : ℝ} (hj : j ∈ t ∨ a = 0) :
    val (raise d j a) l t = val d l t - a * val d l (t.erase j) := by
  rcases hj with hj | rfl
  · exact val_raise hl hj a
  · have : raise d j 0 = d := by
      funext i
      simp [raise]
    rw [this, zero_mul, sub_zero]

/-- **Merging.** The row `i` is a new row, with the number `σ`, in place of the chain. -/
theorem Chain.Good.le_value {c : Chain} {σ : ℝ} (hc : c.Good σ) (σ0 : 0 ≤ σ)
    (h : System d W l t) {i : I} (hi : i ∉ t) (ih : 2 ≤ #t → Bound (#t + 1) I)
    (hs : σ + ∑ x ∈ t, d x ≤ 2) {j k : I} {a b : ℝ} (hj : j ∈ t ∨ a = 0) (hk : k ∈ t ∨ b = 0)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (room : ∀ x ∈ t, d x + (if x = j then a else 0) + (if x = k then b else 0) +
      ∑ y ∈ t.erase x, W x y ≤ 2) : 2 - σ - ∑ x ∈ t, d x ≤ c.value d l t j a k b := by
  have ite0 {p : Prop} [Decidable p] {x : ℝ} (hx : 0 ≤ x) : 0 ≤ if p then x else 0 := by
    split_ifs
    exacts [hx, le_rfl]
  have d0 := h.d_nonneg
  have ds := sum_nonneg d0
  have σ2 : σ ≤ 2 := by linarith
  -- The values with larger numbers `d`.
  have n1 : 0 ≤ val d l t - a * val d l (t.erase j) := by
    rw [← val_raise' h.symm hj]
    refine (h.changeD (fun x hx ↦ add_nonneg (d0 x hx) (ite0 a0)) fun x hx ↦ ?_).val_nonneg
    have := room x hx
    have := ite0 (p := x = k) b0
    linarith
  have n2 : 0 ≤ val d l t - b * val d l (t.erase k) := by
    rw [← val_raise' h.symm hk]
    refine (h.changeD (fun x hx ↦ add_nonneg (d0 x hx) (ite0 b0)) fun x hx ↦ ?_).val_nonneg
    have := room x hx
    have := ite0 (p := x = j) a0
    linarith
  have n3 : 0 ≤ val d l t - a * val d l (t.erase j) - b * val d l (t.erase k) +
      if j = k then 0 else a * b * val d l ((t.erase j).erase k) := by
    have e : val (raise (raise d j a) k b) l t = val d l t - a * val d l (t.erase j) -
        b * val d l (t.erase k) + if j = k then 0 else a * b * val d l ((t.erase j).erase k) := by
      rw [val_raise' h.symm hk, val_raise' h.symm hj]
      split_ifs with hjk
      · rw [← hjk, val_raise_of_notMem h.symm (notMem_erase j t)]
        ring
      · rw [val_raise' h.symm (hj.imp_left fun h ↦ mem_erase.mpr ⟨hjk, h⟩),
          erase_right_comm (a := k)]
        ring
    rw [← e]
    exact (h.changeD (fun x hx ↦ add_nonneg (add_nonneg (d0 x hx) (ite0 a0)) (ite0 b0))
      fun x hx ↦ room x hx).val_nonneg
  have m1 := mul_nonneg a0 (h.mono (erase_subset j t)).val_nonneg
  have m2 := mul_nonneg b0 (h.mono (erase_subset k t)).val_nonneg
  obtain ⟨⟨C0, hL, hR, E0, h1, h2, -⟩, h3⟩ := hc
  -- The weights of the new row.
  obtain ⟨X, Z, X0, X1, Z0, Z1, hXZ, hX, hZ⟩ : ∃ X Z : ℝ, 0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ Z ∧ Z ≤ 1 ∧
      X + Z = 2 - σ ∧ X ≤ c.A - c.R ∧ Z ≤ c.A - c.L := by
    rcases le_total 1 (c.A - c.R) with h | h <;> rcases le_total σ 1 with h' | h'
    · exact ⟨1, 1 - σ, by norm_num, le_rfl, by linarith, by linarith, by ring, h, h1⟩
    · exact ⟨2 - σ, 0, by linarith, by linarith, le_rfl, zero_le_one, by ring, by linarith,
        by linarith⟩
    · exact ⟨c.A - c.R, 2 - σ - (c.A - c.R), by linarith, h, by linarith, by linarith, by ring,
        le_rfl, by linarith⟩
    · rcases le_total (c.A - c.R) (2 - σ) with h'' | h''
      · exact ⟨c.A - c.R, 2 - σ - (c.A - c.R), by linarith, h, by linarith, by linarith, by ring,
          le_rfl, by linarith⟩
      · exact ⟨2 - σ, 0, by linarith, by linarith, le_rfl, zero_le_one, by ring, h'',
          by linarith⟩
  have key : X * (val d l t - a * val d l (t.erase j)) +
      Z * (val d l t - b * val d l (t.erase k)) ≤ c.value d l t j a k b := by
    have e : c.value d l t j a k b = (c.A - c.L - c.R + c.C) * val d l t +
        (c.L - c.C) * (val d l t - a * val d l (t.erase j)) +
        (c.R - c.C) * (val d l t - b * val d l (t.erase k)) +
        c.C * (val d l t - a * val d l (t.erase j) - b * val d l (t.erase k) +
          if j = k then 0 else a * b * val d l ((t.erase j).erase k)) := by
      simp only [Chain.value]
      split_ifs <;> ring
    rw [e]
    have h4 := mul_nonneg C0 n3
    generalize val d l t = M at *
    generalize a * val d l (t.erase j) = M₁ at *
    generalize b * val d l (t.erase k) = M₂ at *
    rcases le_total X (c.L - c.C) with hx | hx <;> rcases le_total Z (c.R - c.C) with hz | hz
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx) n1, mul_nonneg (sub_nonneg.mpr hz) n2,
        mul_nonneg E0 (by linarith : 0 ≤ M)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx) n1, mul_nonneg (sub_nonneg.mpr hz) m2,
        mul_nonneg (by linarith : 0 ≤ c.A - c.L - Z) (by linarith : 0 ≤ M)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx) m1, mul_nonneg (sub_nonneg.mpr hz) n2,
        mul_nonneg (by linarith : 0 ≤ c.A - c.R - X) (by linarith : 0 ≤ M)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx) m1, mul_nonneg (sub_nonneg.mpr hz) m2,
        mul_nonneg (by linarith : 0 ≤ c.A - c.C - X - Z) (by linarith : 0 ≤ M)]
  refine le_trans ?_ key
  have card : #t = 0 ∨ #t = 1 ∨ 2 ≤ #t := by omega
  rcases card with ht | ht | ht
  · obtain rfl := card_eq_zero.mp ht
    simp only [notMem_empty, false_or] at hj hk
    simp [hj, hk, val_empty, ← hXZ]
  · obtain ⟨x, rfl⟩ := card_eq_one.mp ht
    have hx : val d l {x} = 2 - d x := by
      rw [val_eq h.symm (mem_singleton_self x), expand]
      simp [val_empty]
    have e {j : I} {a : ℝ} (hj : j ∈ ({x} : Finset I) ∨ a = 0) :
        a * val d l (({x} : Finset I).erase j) = if x = j then a else 0 := by
      rcases hj with hj | rfl
      · obtain rfl := mem_singleton.mp hj
        simp [val_empty]
      · simp
    have hr := room x (mem_singleton_self x)
    rw [e hj, e hk, hx, sum_singleton]
    rw [sum_singleton] at hs
    simp only [erase_singleton, sum_empty, add_zero] at hr
    have dx := d0 x (mem_singleton_self x)
    have a' : (if x = j then a else 0) ≤ 1 := by split_ifs <;> linarith
    have b' : (if x = k then b else 0) ≤ 1 := by split_ifs <;> linarith
    generalize (if x = j then a else 0) = p at *
    generalize (if x = k then b else 0) = q at *
    have e : X * (2 - d x - p) + Z * (2 - d x - q) =
        (2 - σ) * (1 - d x) + X * (1 - p) + Z * (1 - q) := by
      rw [← hXZ]
      ring
    rw [e]
    rcases le_total σ 1 with h' | h'
    · nlinarith [mul_nonneg (by linarith : 0 ≤ X - (1 - σ)) (sub_nonneg.mpr a'),
        mul_nonneg (by linarith : 0 ≤ Z - (1 - σ)) (sub_nonneg.mpr b'),
        mul_nonneg (sub_nonneg.mpr h') (by linarith : 0 ≤ 2 - d x - p - q)]
    · nlinarith [mul_nonneg X0 (sub_nonneg.mpr a'), mul_nonneg Z0 (sub_nonneg.mpr b'),
        mul_nonneg dx (sub_nonneg.mpr h')]
  · -- The system with the new row.
    let u (x : I) : ℝ := (if x = j then X else 0) + if x = k then Z else 0
    let v (x : I) : ℝ := (if x = j then a else 0) + if x = k then b else 0
    let m (x : I) : ℝ := (if x = j then X * a else 0) + if x = k then Z * b else 0
    let d' (x : I) : ℝ := if x = i then σ else d x
    let l' (x y : I) : ℝ := if x = i then m y else if y = i then m x else l x y
    let W' (x y : I) : ℝ := if x = i then u y else if y = i then v x else W x y
    have u0 (x : I) : 0 ≤ u x := add_nonneg (ite0 X0) (ite0 Z0)
    have v0 (x : I) : 0 ≤ v x := add_nonneg (ite0 a0) (ite0 b0)
    have m0 (x : I) : 0 ≤ m x := add_nonneg (ite0 (mul_nonneg X0 a0)) (ite0 (mul_nonneg Z0 b0))
    have mu (x : I) : m x ≤ u x := by
      refine add_le_add ?_ ?_ <;> split_ifs
      exacts [mul_le_of_le_one_right X0 a1, le_rfl, mul_le_of_le_one_right Z0 b1, le_rfl]
    have mv (x : I) : m x ≤ v x := by
      refine add_le_add ?_ ?_ <;> split_ifs
      exacts [mul_le_of_le_one_left a0 X1, le_rfl, mul_le_of_le_one_left b0 Z1, le_rfl]
    have muv (x : I) : m x ≤ u x * v x := by
      simp only [m, u, v]
      split_ifs <;> nlinarith [mul_nonneg X0 b0, mul_nonneg Z0 a0]
    have ne {x : I} (hx : x ∈ t) : x ≠ i := ne_of_mem_of_not_mem hx hi
    have hl' (x y : I) : l' x y = l' y x := by
      simp only [l']
      split_ifs with e1 e2
      exacts [by rw [e1, e2], rfl, rfl, h.symm x y]
    have H : System d' W' l' (insert i t) := by
      refine ⟨hl', fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_,
        fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
      · rcases mem_insert.mp hx with rfl | hx
        · simpa [d'] using σ0
        · simpa [d', ne hx] using d0 x hx
      · rcases mem_insert.mp hx with rfl | hx
        · simpa [W'] using u0 y
        rcases mem_insert.mp hy with rfl | hy
        · simpa [W', hxy] using v0 x
        · simpa [W', ne hx, ne hy] using h.weight_nonneg x hx y hy hxy
      · rcases mem_insert.mp hx with rfl | hx
        · simpa [l'] using m0 y
        rcases mem_insert.mp hy with rfl | hy
        · simpa [l', hxy] using m0 x
        · simpa [l', ne hx, ne hy] using h.nonneg x hx y hy hxy
      · rcases mem_insert.mp hx with rfl | hx
        · have hy := mem_of_mem_insert_of_ne hy hxy.symm
          simpa [l', W', ne hy] using muv y
        rcases mem_insert.mp hy with rfl | hy
        · simpa [l', W', hxy, mul_comm] using muv x
        · simpa [l', W', ne hx, ne hy] using h.le_mul x hx y hy hxy
      · rcases mem_insert.mp hx with rfl | hx
        · simpa [l', W'] using mu y
        rcases mem_insert.mp hy with rfl | hy
        · simpa [l', W', hxy] using mv x
        · simpa [l', W', ne hx, ne hy] using h.le_weight x hx y hy hxy
      · rcases mem_insert.mp hx with rfl | hx
        · rw [erase_insert hi]
          simp only [d', W', u, ite_true, sum_add_distrib, sum_ite_eq']
          have h1 : (if j ∈ t then X else 0) ≤ X := by split_ifs <;> linarith
          have h2 : (if k ∈ t then Z else 0) ≤ Z := by split_ifs <;> linarith
          linarith
        · rw [erase_insert_of_ne (ne hx).symm, sum_insert fun h ↦ hi (mem_of_mem_erase h)]
          have e : ∑ y ∈ t.erase x, W' x y = ∑ y ∈ t.erase x, W x y :=
            sum_congr rfl fun y hy ↦ by simp [W', ne hx, ne (mem_of_mem_erase hy)]
          have := room x hx
          rw [e]
          simp only [d', W', v, ne hx, ite_false, ite_true]
          linarith
    have hd : ∑ x ∈ t, d' x = ∑ x ∈ t, d x := sum_congr rfl fun x hx ↦ by simp [d', ne hx]
    have hd' : d' i = σ := by simp [d']
    have same (t' : Finset I) (ht : t' ⊆ t) : val d' l' t' = val d l t' :=
      val_congr hl' h.symm (fun x hx ↦ by simp [d', ne (ht hx)]) fun x hx y hy _ ↦ by
        simp [l', ne (ht hx), ne (ht hy)]
    have h4 := ih ht d' W' l' (insert i t) H (card_insert_of_notMem hi)
      (by rwa [sum_insert hi, hd, hd'])
    rw [sum_insert hi, hd, hd', val_eq hl' (mem_insert_self i t), expand, erase_insert hi,
      same t subset_rfl, hd'] at h4
    have e : ∑ x ∈ t, l' i x * val d' l' (t.erase x) =
        X * (a * val d l (t.erase j)) + Z * (b * val d l (t.erase k)) := by
      have e1 (x : I) : l' i x * val d' l' (t.erase x) =
          (if x = j then X * (a * val d l (t.erase j)) else 0) +
            if x = k then Z * (b * val d l (t.erase k)) else 0 := by
        rw [same _ (erase_subset x t)]
        simp only [l', m, ite_true, add_mul, ite_mul, zero_mul]
        congr 1 <;> split_ifs with e
        exacts [by rw [e]; ring, rfl, by rw [e]; ring, rfl]
      simp only [e1, sum_add_distrib, sum_ite_eq']
      rcases hj with hj | hj <;> rcases hk with hk | hk <;> simp [hj, hk]
    rw [e, ← hXZ] at h4
    linarith

end ClearRows.Blocked

module

public import ClearRows.Systems.Matching
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Systems at a corner

Two rows are a heavy pair if both have a weight above `1` on each other. A row is in at most one
heavy pair, so the heavy pairs are given by an involution `π`, with `π i = i` for the other rows.
The weights of a row outside its heavy pair are at most `1`, and their sum is at most
`room d π h i`. The value is linear in these weights. So they can be moved to at most two other
rows.

* `exists_corner`: every system has a value that is at least the value of a system at a corner.
-/

@[expose] public section

namespace ClearRows.Blocked

open Finset

variable {I : Type*}

/-- The heavy pairs are the pairs `i`, `π i`, and their weights are `1 + h i`. -/
structure Pairing (d : I → ℝ) (π : I → I) (h : I → ℝ) (s : Finset I) : Prop where
  invol : ∀ i, π (π i) = i
  symm : ∀ i, h (π i) = h i
  mem : ∀ i ∈ s, π i ∈ s
  nonneg : ∀ i, 0 ≤ h i
  le : ∀ i ∈ s, π i ≠ i → h i + d i ≤ 1

variable [DecidableEq I]

/-- The bound for the sum of the weights of `i` outside its heavy pair. -/
noncomputable def room (d : I → ℝ) (π : I → I) (h : I → ℝ) (i : I) : ℝ :=
  if π i = i then 2 - d i else 1 - h i - d i

/-- The numbers of the pairs, if `V` has the weights outside the heavy pairs. -/
noncomputable def link (π : I → I) (h : I → ℝ) (V : I → I → ℝ) (i j : I) : ℝ :=
  if π i = j then 1 + h i else V i j * V j i

/-- All weights. -/
noncomputable def weight (π : I → I) (h : I → ℝ) (V : I → I → ℝ) (i j : I) : ℝ :=
  if π i = j then 1 + h i else V i j

/-- The conditions for the weights outside the heavy pairs. -/
structure Free (d : I → ℝ) (π : I → I) (h : I → ℝ) (V : I → I → ℝ) (s : Finset I) : Prop where
  nonneg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ V i j
  le_one : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → V i j ≤ 1
  sum_le : ∀ i ∈ s, ∑ j ∈ (s.erase i).erase (π i), V i j ≤ room d π h i

/-- The weights of a row at a corner: as much as possible on `m`, and the rest on `n`. -/
noncomputable def corner (r : ℝ) (m n j : I) : ℝ :=
  if j = m then min r 1 else if j = n then max (r - 1) 0 else 0

variable {d h : I → ℝ} {π : I → I} {V : I → I → ℝ} {s : Finset I}

lemma room_nonneg (hd : ∀ i ∈ s, d i ≤ 2) (hπ : Pairing d π h s) {i : I} (hi : i ∈ s) :
    0 ≤ room d π h i := by
  unfold room
  split_ifs with hp
  · linarith [hd i hi]
  · linarith [hπ.le i hi hp]

lemma room_le (h0 : ∀ i ∈ s, 0 ≤ d i) (hπ : Pairing d π h s) {i : I} (hi : i ∈ s) :
    room d π h i ≤ 2 := by
  unfold room
  split_ifs
  · linarith [h0 i hi]
  · linarith [h0 i hi, hπ.nonneg i]

lemma link_symm (hπ : Pairing d π h s) (V : I → I → ℝ) (i j : I) :
    link π h V i j = link π h V j i := by
  unfold link
  by_cases e : π i = j
  · subst e
    rw [ite_eq_left rfl, ite_eq_left (hπ.invol i), hπ.symm]
  · rw [ite_eq_right e, ite_eq_right fun e' ↦ e (by rw [← e', hπ.invol]), mul_comm]

lemma Free.system (hV : Free d π h V s) (h0 : ∀ i ∈ s, 0 ≤ d i) (hπ : Pairing d π h s) :
    System d (weight π h V) (link π h V) s := by
  refine ⟨link_symm hπ V, h0, fun i hi j hj hij ↦ ?_, fun i hi j hj hij ↦ ?_,
    fun i hi j hj hij ↦ ?_, fun i hi j hj hij ↦ ?_, fun i hi ↦ ?_⟩
  · unfold weight
    split_ifs
    exacts [by linarith [hπ.nonneg i], hV.nonneg i hi j hj hij]
  · unfold link
    split_ifs
    exacts [by linarith [hπ.nonneg i],
      mul_nonneg (hV.nonneg i hi j hj hij) (hV.nonneg j hj i hi hij.symm)]
  · unfold link weight
    by_cases e : π i = j
    · subst e
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (hπ.invol i), hπ.symm]
      nlinarith [hπ.nonneg i]
    · rw [ite_eq_right e, ite_eq_right e, ite_eq_right fun e' ↦ e (by rw [← e', hπ.invol])]
  · unfold link weight
    split_ifs
    exacts [le_rfl, mul_le_of_le_one_right (hV.nonneg i hi j hj hij) (hV.le_one j hj i hi hij.symm)]
  · have h1 := hV.sum_le i hi
    have e : ∑ j ∈ (s.erase i).erase (π i), weight π h V i j =
        ∑ j ∈ (s.erase i).erase (π i), V i j :=
      sum_congr rfl fun j hj ↦ ite_eq_right (ne_of_mem_erase hj).symm
    by_cases hp : π i = i
    · rw [room, ite_eq_left hp] at h1
      rw [hp, erase_eq_of_notMem (notMem_erase i s)] at h1 e
      linarith
    · rw [room, ite_eq_right hp] at h1
      rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hp, hπ.mem i hi⟩), e, weight, ite_eq_left rfl]
      linarith

/-- The largest value of a linear function of weights that are at most `1`. -/
lemma exists_corner_row [Nonempty I] (t : Finset I) {v D : I → ℝ} {r : ℝ} (v0 : ∀ j ∈ t, 0 ≤ v j)
    (v1 : ∀ j ∈ t, v j ≤ 1) (D0 : ∀ j ∈ t, 0 ≤ D j) (hv : ∑ j ∈ t, v j ≤ r) :
    ∃ m n, ∑ j ∈ t, v j * D j ≤ ∑ j ∈ t, corner r m n j * D j := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact ⟨Classical.arbitrary I, Classical.arbitrary I, le_rfl⟩
  obtain ⟨m, hm, hmax⟩ := t.exists_max_image D ht
  have r0 := (sum_nonneg v0).trans hv
  rcases le_total r 1 with hr | hr
  · refine ⟨m, m, ?_⟩
    have e : ∑ j ∈ t, corner r m m j * D j = r * D m := by
      rw [sum_eq_single m (fun j _ hj ↦ by simp [corner, hj]) fun h ↦ absurd hm h]
      simp [corner, hr]
    rw [e]
    calc ∑ j ∈ t, v j * D j ≤ ∑ j ∈ t, v j * D m :=
          sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hmax j hj) (v0 j hj)
      _ ≤ r * D m := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hv (D0 m hm)
  have vm := v1 m hm
  have Dm := D0 m hm
  rw [← add_sum_erase _ _ hm] at hv
  rcases (t.erase m).eq_empty_or_nonempty with ht' | ht'
  · refine ⟨m, m, ?_⟩
    rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm, ht', sum_empty, sum_empty]
    simp only [corner, ite_true, min_eq_right hr]
    nlinarith
  obtain ⟨n, hn, hmax'⟩ := (t.erase m).exists_max_image D ht'
  refine ⟨m, n, ?_⟩
  have hnm := ne_of_mem_erase hn
  have e : ∑ j ∈ t.erase m, corner r m n j * D j = (r - 1) * D n := by
    rw [sum_eq_single n (fun j hj hjn ↦ by simp [corner, hjn, ne_of_mem_erase hj])
      fun h ↦ absurd hn h]
    simp [corner, hnm, hr]
  have h1 : ∑ j ∈ t.erase m, v j * D j ≤ (r - v m) * D n := by
    calc ∑ j ∈ t.erase m, v j * D j ≤ ∑ j ∈ t.erase m, v j * D n :=
          sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hmax' j hj) (v0 j (mem_of_mem_erase hj))
      _ ≤ (r - v m) * D n := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (D0 n (mem_of_mem_erase hn))
  rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm, e]
  simp only [corner, ite_true, min_eq_right hr]
  nlinarith [mul_nonneg (sub_nonneg.mpr vm) (sub_nonneg.mpr (hmax n (mem_of_mem_erase hn)))]

/-- The weights of one row are moved to a corner. -/
lemma exists_corner_step [Nonempty I] (hV : Free d π h V s) (h0 : ∀ i ∈ s, 0 ≤ d i)
    (h1 : ∀ i ∈ s, d i ≤ 2) (hπ : Pairing d π h s) {i : I} (hi : i ∈ s) :
    ∃ m n, Free d π h (fun j ↦ if j = i then corner (room d π h i) m n else V j) s ∧
      val d (link π h fun j ↦ if j = i then corner (room d π h i) m n else V j) s ≤
        val d (link π h V) s := by
  have hS := hV.system h0 hπ
  have r0 := room_nonneg h1 hπ hi
  have r2 := room_le h0 hπ hi
  have sub {j : I} (hj : j ∈ (s.erase i).erase (π i)) : j ∈ s ∧ j ≠ i :=
    ⟨mem_of_mem_erase (mem_of_mem_erase hj), ne_of_mem_erase (mem_of_mem_erase hj)⟩
  let M (j : I) : ℝ := val d (link π h V) ((s.erase i).erase j)
  have M0 (j : I) : 0 ≤ M j :=
    (hS.mono ((erase_subset j _).trans (erase_subset i s))).val_nonneg
  obtain ⟨m, n, hmn⟩ := exists_corner_row ((s.erase i).erase (π i)) (v := V i)
    (D := fun j ↦ V j i * M j) (fun j hj ↦ hV.nonneg i hi j (sub hj).1 (sub hj).2.symm)
    (fun j hj ↦ hV.le_one i hi j (sub hj).1 (sub hj).2.symm)
    (fun j hj ↦ mul_nonneg (hV.nonneg j (sub hj).1 i hi (sub hj).2) (M0 j)) (hV.sum_le i hi)
  have c0 (j : I) : 0 ≤ corner (room d π h i) m n j := by
    unfold corner
    split_ifs
    exacts [le_min r0 zero_le_one, le_max_right _ _, le_rfl]
  have c1 (j : I) : corner (room d π h i) m n j ≤ 1 := by
    unfold corner
    split_ifs
    exacts [min_le_right _ _, max_le (by linarith) zero_le_one, zero_le_one]
  have cs (t : Finset I) : ∑ j ∈ t, corner (room d π h i) m n j ≤ room d π h i := by
    have h2 (j : I) : corner (room d π h i) m n j ≤ (if j = m then min (room d π h i) 1 else 0) +
        if j = n then max (room d π h i - 1) 0 else 0 := by
      have := le_min r0 zero_le_one
      have := le_max_right (room d π h i - 1) 0
      unfold corner
      split_ifs <;> linarith
    refine (sum_le_sum fun j _ ↦ h2 j).trans ?_
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
    have := le_min r0 zero_le_one
    have := le_max_right (room d π h i - 1) 0
    rcases le_total (room d π h i) 1 with hr | hr
    · rw [min_eq_left hr, max_eq_right (by linarith)] at *
      split_ifs <;> linarith
    · rw [min_eq_right hr, max_eq_left (by linarith)] at *
      split_ifs <;> linarith
  let V' (j : I) : I → ℝ := if j = i then corner (room d π h i) m n else V j
  have hV' : Free d π h V' s := by
    refine ⟨fun j hj k hk hjk ↦ ?_, fun j hj k hk hjk ↦ ?_, fun j hj ↦ ?_⟩ <;> simp only [V'] <;>
      split_ifs with e
    exacts [c0 k, hV.nonneg j hj k hk hjk, c1 k, hV.le_one j hj k hk hjk, by
      rw [e]
      exact cs _, hV.sum_le j hj]
  refine ⟨m, n, hV', val_le_val_row hS (link_symm hπ V') hi (fun j hj k hk _ ↦ ?_) ?_⟩
  · simp [link, ne_of_mem_erase hj, ne_of_mem_erase hk]
  have split (U : I → I → ℝ) (hU : ∀ j ∈ s.erase i, U j i = V j i) :
      ∑ j ∈ s.erase i, link π h U i j * M j =
        ∑ j ∈ s.erase i, (if π i = j then (1 + h i) * M j else 0) +
          ∑ j ∈ (s.erase i).erase (π i), U i j * (V j i * M j) := by
    rw [← filter_ne' (s.erase i) (π i), sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [link, hU j hj]
    by_cases e : π i = j
    · simp [e]
    · simp [e, Ne.symm e, mul_assoc]
  change ∑ j ∈ s.erase i, link π h V i j * M j ≤ ∑ j ∈ s.erase i, link π h V' i j * M j
  rw [split V fun _ _ ↦ rfl, split V' fun j hj ↦ by simp [V', ne_of_mem_erase hj]]
  have e : V' i = corner (room d π h i) m n := ite_eq_left rfl
  rw [e]
  linarith

/-- All rows are moved to a corner. -/
lemma exists_corner_all [Nonempty I] (hV : Free d π h V s) (h0 : ∀ i ∈ s, 0 ≤ d i)
    (h1 : ∀ i ∈ s, d i ≤ 2) (hπ : Pairing d π h s) :
    ∃ m n : I → I, Free d π h (fun i ↦ corner (room d π h i) (m i) (n i)) s ∧
      val d (link π h fun i ↦ corner (room d π h i) (m i) (n i)) s ≤ val d (link π h V) s := by
  have key (t : Finset I) (ht : t ⊆ s) : ∃ m n : I → I,
      Free d π h (fun i ↦ if i ∈ t then corner (room d π h i) (m i) (n i) else V i) s ∧
        val d (link π h fun i ↦ if i ∈ t then corner (room d π h i) (m i) (n i) else V i) s ≤
          val d (link π h V) s := by
    induction t using Finset.induction_on with
    | empty => exact ⟨id, id, by simpa using hV, by simp⟩
    | insert i t hit ih =>
      obtain ⟨m, n, h2, h3⟩ := ih ((subset_insert i t).trans ht)
      obtain ⟨m', n', h4, h5⟩ := exists_corner_step h2 h0 h1 hπ (ht (mem_insert_self i t))
      have e : (fun j ↦ if j = i then corner (room d π h i) m' n' else
          if j ∈ t then corner (room d π h j) (m j) (n j) else V j) =
          fun j ↦ if j ∈ insert i t then corner (room d π h j) (Function.update m i m' j)
            (Function.update n i n' j) else V j := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
      rw [e] at h4 h5
      exact ⟨_, _, h4, h5.trans h3⟩
  obtain ⟨m, n, h2, h3⟩ := key s subset_rfl
  have same (i : I) (hi : i ∈ s) : (if i ∈ s then corner (room d π h i) (m i) (n i) else V i) =
      corner (room d π h i) (m i) (n i) := ite_eq_left hi
  refine ⟨m, n, ⟨fun i hi j hj hij ↦ ?_, fun i hi j hj hij ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
  · simpa [hi] using h2.nonneg i hi j hj hij
  · simpa [hi] using h2.le_one i hi j hj hij
  · simpa [hi] using h2.sum_le i hi
  · refine (val_congr (link_symm hπ _) (link_symm hπ _) (fun _ _ ↦ rfl)
      fun i hi j hj _ ↦ ?_).trans_le h3
    simp only [link, same i hi, same j hj]

/-- **Every system can be moved to a corner.** -/
theorem exists_corner [Nonempty I] {W l : I → I → ℝ} (hS : System d W l s)
    (h1 : ∀ i ∈ s, d i ≤ 2) : ∃ (π : I → I) (h : I → ℝ) (m n : I → I), Pairing d π h s ∧
      Free d π h (fun i ↦ corner (room d π h i) (m i) (n i)) s ∧
      val d (link π h fun i ↦ corner (room d π h i) (m i) (n i)) s ≤ val d l s := by
  classical
  let P (i j : I) : Prop := i ∈ s ∧ j ∈ s ∧ i ≠ j ∧ 1 < W i j ∧ 1 < W j i
  have Psymm {i j : I} (h : P i j) : P j i := ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩
  have two {i j k : I} (hi : i ∈ s) (hj : j ∈ s.erase i) (hk : k ∈ s.erase i) (hjk : j ≠ k) :
      W i j + W i k ≤ 2 - d i := by
    have h2 := hS.sum_le i hi
    have h3 : ∑ x ∈ {j, k}, W i x ≤ ∑ x ∈ s.erase i, W i x :=
      sum_le_sum_of_subset_of_nonneg (insert_subset hj (singleton_subset_iff.mpr hk))
        fun x hx _ ↦ hS.weight_nonneg i hi x (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm
    rw [sum_pair hjk] at h3
    linarith
  have uniq {i j k : I} (h : P i j) (h' : P i k) : j = k := by
    by_contra hjk
    have := two h.1 (mem_erase.mpr ⟨h.2.2.1.symm, h.2.1⟩)
      (mem_erase.mpr ⟨h'.2.2.1.symm, h'.2.1⟩) hjk
    linarith [hS.d_nonneg i h.1, h.2.2.2.1, h'.2.2.2.1]
  let π (i : I) : I := if h : ∃ j, P i j then h.choose else i
  have πP {i j : I} (h : P i j) : π i = j := by
    have h' : ∃ j, P i j := ⟨j, h⟩
    simp only [π, h', dite_true]
    exact uniq h'.choose_spec h
  have πP' {i : I} (h : π i ≠ i) : P i (π i) := by
    by_cases h' : ∃ j, P i j
    · obtain ⟨j, hj⟩ := h'
      rwa [πP hj]
    · exact absurd (dite_eq_right h') h
  have invol (i : I) : π (π i) = i := by
    by_cases h : π i = i
    · rw [h, h]
    · exact πP (Psymm (πP' h))
  let h (i : I) : ℝ := if π i = i then 0 else min (W i (π i)) (W (π i) i) - 1
  have hπ : Pairing d π h s := by
    refine ⟨invol, fun i ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_, fun i hi hp ↦ ?_⟩
    · simp only [h, invol, eq_comm (a := i), min_comm]
    · by_cases hp : π i = i
      · rwa [hp]
      · exact (πP' hp).2.1
    · simp only [h]
      split_ifs with hp
      · exact le_rfl
      · have := πP' hp
        exact sub_nonneg.mpr (le_min this.2.2.2.1.le this.2.2.2.2.le)
    · have h2 := hS.sum_le i hi
      have h3 := single_le_sum (f := W i) (fun x hx ↦ hS.weight_nonneg i hi x
        (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm) (mem_erase.mpr ⟨hp, (πP' hp).2.1⟩)
      have h4 := min_le_left (W i (π i)) (W (π i) i)
      simp only [h, hp, ite_false]
      linarith
  let V (i j : I) : ℝ := min (W i j) 1
  have hV : Free d π h V s := by
    refine ⟨fun i hi j hj hij ↦ le_min (hS.weight_nonneg i hi j hj hij) zero_le_one,
      fun i _ j _ _ ↦ min_le_right _ _, fun i hi ↦ ?_⟩
    have h2 := hS.sum_le i hi
    have h3 : ∑ j ∈ (s.erase i).erase (π i), V i j ≤ ∑ j ∈ (s.erase i).erase (π i), W i j :=
      sum_le_sum fun j _ ↦ min_le_left _ _
    refine h3.trans ?_
    unfold room
    split_ifs with hp
    · rw [hp, erase_eq_of_notMem (notMem_erase i s)]
      linarith
    · rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hp, (πP' hp).2.1⟩)] at h2
      have h4 := min_le_left (W i (π i)) (W (π i) i)
      simp only [h, hp, ite_false]
      linarith
  have hS' := hV.system hS.d_nonneg hπ
  -- Both systems have the weights `W`.
  have hW : System d W (link π h V) s := by
    refine ⟨hS'.symm, hS.d_nonneg, hS.weight_nonneg, hS'.nonneg, fun i hi j hj hij ↦ ?_,
      fun i hi j hj hij ↦ ?_, hS.sum_le⟩
    all_goals
      have w0 := hS.weight_nonneg i hi j hj hij
      have w0' := hS.weight_nonneg j hj i hi hij.symm
      by_cases hp : π i = j
      · subst hp
        have := πP' hij.symm
        have h2 := min_le_left (W i (π i)) (W (π i) i)
        have h3 := min_le_right (W i (π i)) (W (π i) i)
        have h4 := this.2.2.2
        simp only [link, h, hij.symm, ite_true, ite_false]
        nlinarith
      · simp only [link, hp, ite_false, V]
        first
        | exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min w0' zero_le_one) w0
        | exact (mul_le_of_le_one_right (le_min w0 zero_le_one) (min_le_right _ _)).trans
            (min_le_left _ _)
  have le : val d (link π h V) s ≤ val d l s := by
    refine val_le_val hS hW fun i hi j hj hij ↦ ?_
    have h2 := hS.le_weight i hi j hj hij
    have h3 := hS.le_weight j hj i hi hij.symm
    have h4 := hS.le_mul i hi j hj hij
    rw [hS.symm j i] at h3
    by_cases hp : π i = j
    · subst hp
      simp only [link, h, hij.symm, ite_true, ite_false]
      linarith [le_min h2 h3]
    · have h5 : ¬ (1 < W i j ∧ 1 < W j i) := fun h ↦ hp (πP ⟨hi, hj, hij, h⟩)
      simp only [link, hp, ite_false, V]
      rcases le_or_gt (W i j) 1 with h6 | h6
      · rcases le_or_gt (W j i) 1 with h7 | h7
        · rwa [min_eq_left h6, min_eq_left h7]
        · rwa [min_eq_left h6, min_eq_right h7.le, mul_one]
      · rw [min_eq_right h6.le, one_mul]
        exact le_min h3 (h3.trans (not_lt.mp fun h7 ↦ h5 ⟨h6, h7⟩))
  obtain ⟨m, n, h2, h3⟩ := exists_corner_all hV hS.d_nonneg h1 hπ
  exact ⟨π, h, m, n, hπ, h2, h3.trans le⟩

end ClearRows.Blocked

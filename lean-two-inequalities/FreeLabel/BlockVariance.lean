module

public import FreeLabel.Blocks
public import FreeLabel.Criterion
public import FreeLabel.Star
import FreeLabel.Signs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Systems with blocks

If every label is in a block or has all its partners in one row, the bound for the variance of the
free mass of a row holds. The labels of the row fall into groups by the row or the block in which
their partners are. Labels of different groups have correlations of at most `0`, and in one group
all blocked labels are in conflict with one chosen label.
-/

public section

namespace FreeLabel

open Finset Function TwoInequalities
open scoped Classical

variable {R : Type*} {L : R → Type*} {β : Type*}

/-- The mass of the partners of `v` in the row `j`. -/
noncomputable def loadIn [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r))
    (m : (Σ r, L r) → ℝ) (v : Σ r, L r) (j : R) : ℝ := ∑ a, conflict G v ⟨j, a⟩ * m ⟨j, a⟩

/-- The row or the block in which `v` has its partners. -/
noncomputable def group (G : SimpleGraph (Σ r, L r)) (block : (Σ r, L r) → Option β)
    (v : Σ r, L r) : Option (R ⊕ β) :=
  if h : ∃ b, block v = some b then some (.inr h.choose)
  else if h : ∃ u, G.Adj v u ∧ u.1 ≠ v.1 then some (.inl h.choose.1) else none

variable [Fintype R] [∀ r, Fintype (L r)] [Fintype β]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z : R → ℝ} {A B : Finset R}
  {block : (Σ r, L r) → Option β} {i : R}

/-! ### Signs -/

omit [Fintype R] [Fintype β] in
private theorem sign_nonneg (hm : ∀ v, 0 ≤ m v) (p q : R ⊕ β) :
    0 ≤ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ -1) p * Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ -1) q *
      pairMass G block m p q := by
  have h : ∀ r b, 0 ≤ share block m r b := fun r b ↦ sum_nonneg fun a _ ↦ by
    split_ifs
    exacts [hm _, le_rfl]
  have h1 : ∀ r s, 0 ≤ link G (fun v ↦ if block v = none then m v else 0) r s :=
    link_nonneg fun v ↦ by
      split_ifs
      exacts [hm v, le_rfl]
  rcases p with r | b <;> rcases q with s | c <;> simp [pairMass, h, h1]

private theorem count_sign (hG : IsBlocks G block) (hm : ∀ v, 0 ≤ m v) {p q : R ⊕ β}
    (hp : p ∈ B.disjSum univ) (hq : q ∈ B.disjSum univ) (hpq : p ≠ q) :
    0 ≤ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ -1) p * Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ -1) q *
      (matchingSum (pointMass block m z) (pairMass G block m) ((B.disjSum univ).erase p) *
        matchingSum (pointMass block m z) (pairMass G block m) ((B.disjSum univ).erase q) -
          count G m z B * matchingSum (pointMass block m z) (pairMass G block m)
            (((B.disjSum univ).erase p).erase q)) := by
  have h := hG.count_eq_matchingSum (m := m) (z := z) (A := B) (F := ∅)
  rw [without_empty, compl_empty] at h
  rw [h]
  have h1 := path_sign (x := pointMass block m z) (pairMass_symm (G := G) (block := block) (m := m))
    (fun a ↦ by cases a <;> simp) (sign_nonneg hm) hp hq hpq
  convert h1

theorem IsBlocks.rows_le (hG : IsBlocks G block) (hm : ∀ v, 0 ≤ m v) {j k : R} (hj : j ∈ B)
    (hk : k ∈ B) (hjk : j ≠ k) : count G m z B * count G m z ((B.erase j).erase k) ≤
      count G m z (B.erase j) * count G m z (B.erase k) := by
  have h := count_sign (z := z) hG hm (B := B) (p := .inl j) (q := .inl k) (by simpa) (by simpa)
    (by simpa)
  have e : ∀ A : Finset R, matchingSum (pointMass block m z) (pairMass G block m)
      (A.disjSum univ) = count G m z A := fun A ↦ by
    have h := hG.count_eq_matchingSum (m := m) (z := z) (A := A) (F := ∅)
    rw [without_empty, compl_empty] at h
    exact h.symm
  simp only [erase_inl, e, Sum.elim_inl, one_mul] at h
  linarith

theorem IsBlocks.blocks_le (hG : IsBlocks G block) (hm : ∀ v, 0 ≤ m v) {b c : β} (hbc : b ≠ c) :
    count G m z B * count G (without block {c, b} m) z B ≤
      count G (without block {b} m) z B * count G (without block {c} m) z B := by
  have h := count_sign (z := z) hG hm (B := B) (p := .inr b) (q := .inr c) (by simp) (by simp)
    (by simpa)
  rw [hG.count_eq_matchingSum, hG.count_eq_matchingSum, hG.count_eq_matchingSum]
  simp only [erase_inr, Sum.elim_inr] at h
  rw [compl_insert, compl_singleton, compl_singleton]
  linarith

theorem IsBlocks.row_block_le (hG : IsBlocks G block) (hm : ∀ v, 0 ≤ m v) {j : R} (hj : j ∈ B)
    (b : β) : count G m z (B.erase j) * count G (without block {b} m) z B ≤
      count G m z B * count G (without block {b} m) z (B.erase j) := by
  have h := count_sign (z := z) hG hm (B := B) (p := .inl j) (q := .inr b) (by simpa) (by simp)
    (by simp)
  have e := hG.count_eq_matchingSum (m := m) (z := z) (A := B.erase j) (F := ∅)
  rw [without_empty, compl_empty] at e
  rw [hG.count_eq_matchingSum (F := {b}), hG.count_eq_matchingSum (F := {b}), e]
  simp only [erase_inl, erase_inr, Sum.elim_inr, Sum.elim_inl] at h
  rw [compl_singleton]
  linarith

/-! ### Two labels of one row -/

omit [Fintype R] [∀ r, Fintype (L r)] [Fintype β] in
theorem IsBlocks.partner (hG : IsBlocks G block) {u v : Σ r, L r} (hv : block v = none)
    (h : G.Adj v u) (hu : u.1 ≠ v.1) : block u = none := by
  by_contra h'
  obtain ⟨b, h'⟩ := Option.ne_none_iff_exists'.mp h'
  exact Option.some_ne_none b ((hG.closed u v b h' h.symm hu.symm).symm.trans hv)

omit [Fintype β] in
theorem IsBlocks.total_blocked (hG : IsBlocks G block) {u v : Σ r, L r} (hv : block v = none)
    (h : G.Adj v u) (hu : u.1 ≠ v.1) (huA : u.1 ∈ A) (hvA : v.1 ∉ A)
    (f : (∀ r, Option (L r)) → ℝ)
    (hf : ∀ a, G.Adj v ⟨u.1, a⟩ → ∀ x, x u.1 = none → f (update x u.1 (some a)) = f x) :
    total G m z A (fun x ↦ isBlocked G v x * f x) =
      loadIn G m v u.1 * total G m z (A.erase u.1) f :=
  total_blocked_mul huA hu (fun w hw hw' ↦ hG.one v w u hv hw h hw' hu)
    (fun w y hw hw' hy hy' ↦ by
      rw [hG.one w y v (hG.partner hv hw hw') hy hw.symm hy' hw'.symm]
      exact hvA) f hf

omit [Fintype R] [∀ r, Fintype (L r)] in
/-- A label without partners in the rows of `A`. -/
theorem isFree_eq_one {v : Σ r, L r} (h : ∀ u, G.Adj v u → u.1 ≠ v.1 → u.1 ∉ A)
    {x : ∀ r, Option (L r)} (hx : ∀ r ∉ A, x r = none) : isFree G v x = 1 := by
  refine ite_eq_left fun s hs b hb hadj ↦ ?_
  rw [hx s (h ⟨s, b⟩ hadj hs)] at hb
  simp at hb

omit [Fintype R] [∀ r, Fintype (L r)] [Fintype β] in
theorem group_of_some {v : Σ r, L r} {b : β} (h : block v = some b) :
    group G block v = some (.inr b) := by
  have h' : ∃ b, block v = some b := ⟨b, h⟩
  rw [group, dite_eq_left h', Option.some_inj.mp (h'.choose_spec.symm.trans h)]

omit [Fintype R] [∀ r, Fintype (L r)] [Fintype β] in
theorem IsBlocks.group_of_none (hG : IsBlocks G block) {u v : Σ r, L r} (hv : block v = none)
    (h : G.Adj v u) (hu : u.1 ≠ v.1) : group G block v = some (.inl u.1) := by
  have h' : ∃ u, G.Adj v u ∧ u.1 ≠ v.1 := ⟨u, h, hu⟩
  rw [group, dite_eq_right (by simp [hv]), dite_eq_left h',
    hG.one v h'.choose u hv h'.choose_spec.1 h h'.choose_spec.2 hu]

omit [Fintype β] in
private theorem total_isFree (v : Σ r, L r) (f : (∀ r, Option (L r)) → ℝ) :
    total G m z B (fun x ↦ isFree G v x * f x) =
      total G m z B f - total G m z B fun x ↦ isBlocked G v x * f x := by
  simp only [isBlocked, total, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ ↦ by ring

private theorem pair_mixed (hG : IsBlocks G block) (hm : ∀ v, 0 ≤ m v) {u v w : Σ r, L r}
    {b : β} (hv : block v = none) (h : G.Adj v u) (hu : u.1 ≠ v.1) (huB : u.1 ∈ B)
    (hvB : v.1 ∉ B) (hw : block w = some b) (hwB : w.1 ∉ B) :
    count G m z B * total G m z B (fun x ↦ isFree G v x * isFree G w x) ≤
      total G m z B (isFree G v) * total G m z B (isFree G w) := by
  have e : ∀ A : Finset R, w.1 ∉ A →
      total G m z A (isFree G w) = count G (without block {b} m) z A := fun A hA ↦ by
    have := hG.total_free_mul (F := ∅) (m := m) (z := z) hw hA fun _ ↦ 1
    simp only [without_empty, mul_one, insert_empty_eq] at this
    exact this
  have h1 := total_isFree (G := G) (m := m) (z := z) (B := B) v (isFree G w)
  have h2 := total_isFree (G := G) (m := m) (z := z) (B := B) v fun _ ↦ 1
  rw [hG.total_blocked hv h hu huB hvB _ fun a ha x hx ↦ isFree_update (fun hne hadj ↦ ?_) hx,
    e B hwB, e _ fun h ↦ hwB (mem_of_mem_erase h)] at h1
  · rw [hG.total_blocked hv h hu huB hvB _ fun a ha x hx ↦ rfl] at h2
    simp only [mul_one] at h2
    change total G m z B (isFree G v) = count G m z B - _ * count G m z (B.erase u.1) at h2
    have h3 : 0 ≤ loadIn G m v u.1 := sum_nonneg fun a _ ↦ mul_nonneg (conflict_nonneg _ _) (hm _)
    have h4 := mul_le_mul_of_nonneg_left (hG.row_block_le (z := z) hm huB b) h3
    rw [h1, h2, e B hwB]
    linarith
  · have h5 := hG.closed w ⟨u.1, a⟩ b hw hadj hne
    rw [hG.partner hv ha hu] at h5
    exact Option.some_ne_none b h5.symm

/-- **Correlations.** Labels of different groups are not blocked together more often than if they
were independent. -/
theorem IsBlocks.pair_le (hG : IsBlocks G block) (hm : ∀ v, 0 ≤ m v) {v w : Σ r, L r}
    (hvB : v.1 ∉ B) (hwB : w.1 ∉ B) (hne : group G block v ≠ group G block w) :
    count G m z B * total G m z B (fun x ↦ isFree G v x * isFree G w x) ≤
      total G m z B (isFree G v) * total G m z B (isFree G w) := by
  by_cases h1 : ∀ u, G.Adj v u → u.1 ≠ v.1 → u.1 ∉ B
  · rw [total_congr (g := isFree G w) fun x hx ↦ by rw [isFree_eq_one h1 hx, one_mul],
      total_congr (f := isFree G v) (g := fun _ ↦ 1) fun x hx ↦ isFree_eq_one h1 hx]
    exact le_rfl
  by_cases h2 : ∀ u, G.Adj w u → u.1 ≠ w.1 → u.1 ∉ B
  · rw [total_congr (g := isFree G v) fun x hx ↦ by rw [isFree_eq_one h2 hx, mul_one],
      total_congr (f := isFree G w) (g := fun _ ↦ 1) fun x hx ↦ isFree_eq_one h2 hx, mul_comm]
    exact le_rfl
  push Not at h1 h2
  obtain ⟨u, h, hu, huB⟩ := h1
  obtain ⟨y, h', hy, hyB⟩ := h2
  cases hv : block v with
  | some b =>
    cases hw : block w with
    | some c =>
      have hbc : b ≠ c := by
        rintro rfl
        exact hne ((group_of_some hv).trans (group_of_some hw).symm)
      have e : ∀ {v : Σ r, L r} {b : β}, block v = some b → v.1 ∉ B →
          total G m z B (isFree G v) = count G (without block {b} m) z B := fun {v b} hv hvB ↦ by
        have := hG.total_free_mul (F := ∅) (m := m) (z := z) hv hvB fun _ ↦ 1
        simp only [without_empty, mul_one, insert_empty_eq] at this
        exact this
      have h3 := hG.total_free_mul (F := ∅) (m := m) (z := z) hv hvB (isFree G w)
      have h4 := hG.total_free_mul (F := {b}) (m := m) (z := z) hw hwB fun _ ↦ 1
      simp only [without_empty, mul_one, insert_empty_eq] at h3 h4
      rw [h3, h4, e hv hvB, e hw hwB]
      exact hG.blocks_le hm hbc
    | none =>
      have h3 := pair_mixed (z := z) hG hm hw h' hy hyB hwB hv hvB
      simpa only [mul_comm] using h3
  | none =>
    cases hw : block w with
    | some c => exact pair_mixed hG hm hv h hu huB hvB hw hwB
    | none =>
      have huy : u.1 ≠ y.1 := by
        intro huy
        exact hne ((hG.group_of_none hv h hu).trans (huy ▸ (hG.group_of_none hw h' hy).symm))
      have h3 := total_isFree (G := G) (m := m) (z := z) (B := B) v (isFree G w)
      have h4 := total_isFree (G := G) (m := m) (z := z) (B := B) v fun _ ↦ 1
      have h5 := total_isFree (G := G) (m := m) (z := z) (B := B) w fun _ ↦ 1
      have h6 := total_isFree (G := G) (m := m) (z := z) (B := B.erase u.1) w fun _ ↦ 1
      rw [hG.total_blocked hv h hu huB hvB _ fun a ha x hx ↦ isFree_update (fun _ hadj ↦
        huy (hG.one w ⟨u.1, a⟩ y hw hadj h' ‹_› hy)) hx] at h3
      rw [hG.total_blocked hv h hu huB hvB _ fun a ha x hx ↦ rfl] at h4
      rw [hG.total_blocked hw h' hy hyB hwB _ fun a ha x hx ↦ rfl] at h5
      rw [hG.total_blocked hw h' hy (mem_erase.mpr ⟨huy.symm, hyB⟩)
        (fun h ↦ hwB (mem_of_mem_erase h)) _ fun a ha x hx ↦ rfl] at h6
      simp only [mul_one] at h4 h5 h6
      have h7 : ∀ v j, 0 ≤ loadIn G m v j := fun v j ↦
        sum_nonneg fun a _ ↦ mul_nonneg (conflict_nonneg _ _) (hm _)
      have h8 := mul_le_mul_of_nonneg_left (hG.rows_le (z := z) hm huB hyB huy)
        (mul_nonneg (h7 v u.1) (h7 w y.1))
      change total G m z B (isFree G v) = count G m z B - _ * count G m z (B.erase u.1) at h4
      change total G m z B (isFree G w) = count G m z B - _ * count G m z (B.erase y.1) at h5
      change total G m z (B.erase u.1) (isFree G w) = count G m z (B.erase u.1) -
        _ * count G m z ((B.erase u.1).erase y.1) at h6
      rw [h3, h4, h5, h6]
      linarith

/-! ### The variance -/

omit [Fintype β] in
private theorem variance_eq (μ : L i → ℝ) : count G m z B *
    total G m z B (fun x ↦ (∑ a, μ a * isFree G ⟨i, a⟩ x) ^ 2) -
      total G m z B (fun x ↦ ∑ a, μ a * isFree G ⟨i, a⟩ x) ^ 2 =
    ∑ a, ∑ a', μ a * μ a' * (count G m z B * total G m z B (fun x ↦
      isFree G ⟨i, a⟩ x * isFree G ⟨i, a'⟩ x) -
        total G m z B (isFree G ⟨i, a⟩) * total G m z B (isFree G ⟨i, a'⟩)) := by
  have h1 : ∀ x, (∑ a, μ a * isFree G ⟨i, a⟩ x) ^ 2 =
      ∑ a, μ a * ∑ a', μ a' * (isFree G ⟨i, a⟩ x * isFree G ⟨i, a'⟩ x) := fun x ↦ by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun a' _ ↦ by ring
  simp only [h1]
  rw [total_sum]
  simp only [total_sum]
  rw [sq, sum_mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun a' _ ↦ by ring

omit [Fintype β] in
/-- The labels of one group are blocked by one label. -/
private theorem group_blocked_le (hG : IsBlocks G block) (hm : ∀ v, 0 ≤ m v)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) (g : Option (R ⊕ β)) {x : ∀ r, Option (L r)}
    (hc : Compatible G x) : ∑ a, (if group G block ⟨i, a⟩ = g then m ⟨i, a⟩ else 0) *
      (1 - isFree G ⟨i, a⟩ x) ≤ 1 := by
  by_cases hall : ∀ a, group G block ⟨i, a⟩ = g → Free G x ⟨i, a⟩
  · refine (sum_eq_zero fun a _ ↦ ?_).trans_le zero_le_one
    split_ifs with h
    · rw [isFree, ite_eq_left (hall a h), sub_self, mul_zero]
    · rw [zero_mul]
  push Not at hall
  obtain ⟨a, ha, hf⟩ := hall
  unfold Free at hf
  push Not at hf
  obtain ⟨s, hs, b, hb, hadj⟩ := hf
  refine le_trans ?_ (load ⟨s, b⟩)
  rw [Fintype.sum_sigma]
  refine le_trans (sum_le_sum fun a' _ ↦ ?_) (single_le_sum (f := fun r ↦ ∑ c : L r,
    conflict G ⟨s, b⟩ ⟨r, c⟩ * m ⟨r, c⟩) (fun r _ ↦ sum_nonneg fun c _ ↦
      mul_nonneg (conflict_nonneg _ _) (hm _)) (mem_univ i))
  have h0 : 0 ≤ conflict G ⟨s, b⟩ ⟨i, a'⟩ * m ⟨i, a'⟩ := mul_nonneg (conflict_nonneg _ _) (hm _)
  by_cases ha' : group G block ⟨i, a'⟩ = g
  swap
  · rwa [ite_eq_right ha', zero_mul]
  by_cases hf : Free G x ⟨i, a'⟩
  · rwa [isFree, ite_eq_left hf, sub_self, mul_zero]
  have h1 := hf
  unfold Free at h1
  push Not at h1
  obtain ⟨s', hs', b', hb', hadj'⟩ := h1
  have hss : s = s' := by
    cases hv : block ⟨i, a⟩ with
    | some c =>
      have h2 : block ⟨i, a'⟩ = some c := by
        cases hv' : block ⟨i, a'⟩ with
        | some c' =>
          have := (group_of_some (G := G) hv).symm.trans
            (ha.trans (ha'.symm.trans (group_of_some hv')))
          simpa using this.symm
        | none =>
          have := (group_of_some (G := G) hv).symm.trans
            (ha.trans (ha'.symm.trans (hG.group_of_none hv' hadj' hs')))
          simp at this
      by_contra hne
      exact hc s s' hne b hb b' hb' (hG.inside _ _ c (hG.closed _ _ c hv hadj hs)
        (hG.closed _ _ c h2 hadj' hs') hne)
    | none =>
      cases hv' : block ⟨i, a'⟩ with
      | some c' =>
        have := (hG.group_of_none hv hadj hs).symm.trans
          (ha.trans (ha'.symm.trans (group_of_some hv')))
        simp at this
      | none =>
        have := (hG.group_of_none hv hadj hs).symm.trans
          (ha.trans (ha'.symm.trans (hG.group_of_none hv' hadj' hs')))
        simpa using this
  subst hss
  obtain rfl := Option.mem_unique hb hb'
  rw [ite_eq_left ha', isFree, ite_eq_right hf, sub_zero, mul_one, conflict,
    ite_eq_left ⟨hs.symm, hadj'.symm⟩, one_mul]

/-- **The variance of the free mass** in a system with blocks. -/
theorem IsBlocks.bounded (hG : IsBlocks G block) (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 ≤ z r)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) (hi : i ∉ B) : Bounded G m z i B := by
  intro w hw
  set cov : L i → L i → ℝ := fun a a' ↦ count G m z B * total G m z B (fun x ↦
    isFree G ⟨i, a⟩ x * isFree G ⟨i, a'⟩ x) -
      total G m z B (isFree G ⟨i, a⟩) * total G m z B (isFree G ⟨i, a'⟩) with hcov
  set g : L i → Option (R ⊕ β) := fun a ↦ group G block ⟨i, a⟩ with hg
  set d : L i → ℝ := fun a ↦ m ⟨i, a⟩ * w a ^ 2 * (total G m z B (isFree G ⟨i, a⟩) *
    (count G m z B - total G m z B (isFree G ⟨i, a⟩))) with hd
  have one_group : ∀ k, ∑ a, ∑ a', (if g a = k then m ⟨i, a⟩ else 0) * w a *
      ((if g a' = k then m ⟨i, a'⟩ else 0) * w a') * cov a a' ≤
        ∑ a, if g a = k then d a else 0 := by
    intro k
    set m' : (Σ r, L r) → ℝ := fun v ↦ if v.1 = i ∧ group G block v ≠ k then 0 else m v with hm'
    have hm0 : ∀ v, 0 ≤ m' v := fun v ↦ by
      simp only [hm']
      split_ifs
      exacts [le_rfl, hm v]
    have hmi : ∀ a, m' ⟨i, a⟩ = if g a = k then m ⟨i, a⟩ else 0 := fun a ↦ by
      by_cases h : group G block ⟨i, a⟩ = k <;> simp [hm', hg, h]
    have htot : ∀ f, total G m' z B f = total G m z B f := total_congr_mass fun v hv ↦ by
      simp only [hm']
      exact ite_eq_right (by
        rintro ⟨rfl, -⟩
        exact hi hv)
    have hfree : freeMass G m' i w =
        fun x ↦ ∑ a, (if g a = k then m ⟨i, a⟩ else 0) * w a * isFree G ⟨i, a⟩ x := by
      funext x
      simp only [freeMass, hmi]
    have h1 := bounded_of_blocked_le (G := G) (m := m') (z := z) (i := i) (B := B) hm0 hz
      (fun x hx _ ↦ by simpa only [hmi] using group_blocked_le hG hm load k hx) w hw
    rw [hfree] at h1
    simp only [count, htot, hmi] at h1
    rw [← sub_le_iff_le_add'] at h1
    have h2 : ∑ a, (if g a = k then m ⟨i, a⟩ else 0) * w a ^ 2 * (total G m z B (isFree G ⟨i, a⟩) *
        (total G m z B (fun _ ↦ 1) - total G m z B (isFree G ⟨i, a⟩))) =
          ∑ a, if g a = k then d a else 0 := sum_congr rfl fun a _ ↦ by
      split_ifs
      · rfl
      · simp
    exact (variance_eq _).symm.trans_le (h1.trans_eq h2)
  rw [← sub_le_iff_le_add']
  refine (variance_eq fun a ↦ m ⟨i, a⟩ * w a).trans_le ?_
  calc ∑ a, ∑ a', m ⟨i, a⟩ * w a * (m ⟨i, a'⟩ * w a') * cov a a'
      ≤ ∑ a, ∑ a', if g a' = g a then m ⟨i, a⟩ * w a * (m ⟨i, a'⟩ * w a') * cov a a' else 0 := by
        refine sum_le_sum fun a _ ↦ sum_le_sum fun a' _ ↦ ?_
        split_ifs with h
        · exact le_rfl
        · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (hm _) (hw a))
            (mul_nonneg (hm _) (hw a'))) (sub_nonpos.mpr (hG.pair_le hm hi hi (Ne.symm h)))
    _ = ∑ k ∈ univ.image g, ∑ a, ∑ a', (if g a = k then m ⟨i, a⟩ else 0) * w a *
          ((if g a' = k then m ⟨i, a'⟩ else 0) * w a') * cov a a' := by
        symm
        rw [sum_comm]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [sum_eq_single (g a)]
        · refine sum_congr rfl fun a' _ ↦ ?_
          by_cases h : g a' = g a <;> simp [h]
        · intro k _ hk
          refine sum_eq_zero fun a' _ ↦ ?_
          rw [ite_eq_right hk.symm]
          simp
        · exact fun h ↦ absurd (mem_image_of_mem g (mem_univ a)) h
    _ ≤ ∑ k ∈ univ.image g, ∑ a, if g a = k then d a else 0 := sum_le_sum fun k _ ↦ one_group k
    _ = ∑ a, d a := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [sum_ite_eq, ite_eq_left (mem_image_of_mem g (mem_univ a))]

/-- **Systems with blocks**: the inequality (6.4) for the rows in `A`. -/
theorem IsBlocks.sum_sub_nonneg (hG : IsBlocks G block) (hm : ∀ v, 0 ≤ m v) (hz : ∀ r, 0 < z r)
    (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2) (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) (A : Finset R) :
    0 ≤ ∑ i ∈ A, (count G m z A / count G m z (A.erase i) -
      (z i ^ 2 + 4 * z i) * (count G m z (A.erase i) / count G m z A)) :=
  FreeLabel.sum_sub_nonneg hm hz mass load A fun i _ ↦
    hG.bounded hm (fun r ↦ (hz r).le) load (notMem_erase i A)

end FreeLabel

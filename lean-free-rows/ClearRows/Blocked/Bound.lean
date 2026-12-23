module

public import ClearRows.Blocked.Corner
public import ClearRows.Blocked.Merge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bound for all systems

* `bound`: for one row and for at least three rows, the value is at least `2 - ∑ i, d i`, if this
  sum is at most `2`. The proof is by induction on the number of rows. At a corner, a row or a heavy
  pair forms a chain with the next row or heavy pair, and this chain can be replaced by one row.
-/

@[expose] public section

namespace ClearRows.Blocked

open Finset

variable {I : Type*} [DecidableEq I]

/-- A weaker bound, which holds for two rows as well. -/
lemma le_val_of_card_two {d : I → ℝ} {W l : I → I → ℝ} {t : Finset I} (h : System d W l t)
    (ht : #t = 2) : Chain.weak (∑ i ∈ t, d i) ≤ val d l t := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp ht
  have hi : i ∈ ({i, j} : Finset I) := by simp
  have hj : j ∈ ({i, j} : Finset I) := by simp
  have ei : ({i, j} : Finset I).erase i = {j} := by simp [hij]
  have ej : ({i, j} : Finset I).erase j = {i} := by
    rw [pair_comm]
    simp [hij.symm]
  have e : val d l {i, j} = (2 - d i) * (2 - d j) - l i j := by
    rw [val_eq h.symm hi, expand, ei, val_eq h.symm (mem_singleton_self j), expand]
    simp [val_empty]
  have h1 := h.sum_le i hi
  have h2 := h.sum_le j hj
  have h3 := h.le_weight i hi j hj hij
  have h4 := h.le_weight j hj i hi hij.symm
  have h7 := h.weight_nonneg i hi j hj hij
  have h8 := h.weight_nonneg j hj i hi hij.symm
  rw [ei, sum_singleton] at h1
  rw [ej, sum_singleton] at h2
  rw [h.symm j i] at h4
  have h5 := h.d_nonneg i hi
  have h6 := h.d_nonneg j hj
  rw [sum_pair hij, e]
  rcases le_total (d i) (d j) with h | h
  · rw [add_comm]
    linarith [Chain.weak_add_le h5 h (by linarith)]
  · linarith [Chain.weak_add_le h6 h (by linarith)]

/-- The product of the bounds for two parts without pairs between them. -/
lemma le_mul_of_bounds {x y σ τ : ℝ} (σ0 : 0 ≤ σ) (τ0 : 0 ≤ τ) (hs : σ + τ ≤ 2)
    (hx : Chain.weak σ ≤ x) (hy : Chain.weak τ ≤ y) : 2 - σ - τ ≤ x * y :=
  (Chain.le_weak_mul σ0 τ0 hs).trans (mul_le_mul hx hy (Chain.weak_nonneg (by linarith))
    ((Chain.weak_nonneg (by linarith)).trans hx))

/-- The weights of a system at a corner. -/
noncomputable def cw (d : I → ℝ) (π : I → I) (h : I → ℝ) (m n : I → I) (i : I) : I → ℝ :=
  corner (room d π h i) (m i) (n i)

/-- A system at a corner. -/
structure Cornered (d : I → ℝ) (π : I → I) (h : I → ℝ) (m n : I → I) (s : Finset I) : Prop where
  d_nonneg : ∀ i ∈ s, 0 ≤ d i
  sum_d : ∑ i ∈ s, d i ≤ 2
  pairing : Pairing d π h s
  free : Free d π h (cw d π h m n) s

/-- The pairs of the row `i` with the rows `t`: there is at most one, with the row `k`. The row `k`
has the weight `b` on `i`, and `i` has the weight `y` on `k`. If there is none, then `b = 0`. -/
structure Exit (l V : I → I → ℝ) (t : Finset I) (i : I) (y : ℝ) (k : I) (b : ℝ) : Prop where
  mem : k ∈ t ∨ b = 0
  nonneg : 0 ≤ b
  le_one : b ≤ 1
  eq : b ≠ 0 → b = V k i
  dead : b = 0 → k = i
  link : ∀ x ∈ t, l i x = if x = k then y * b else 0

section Cornered

variable {d h : I → ℝ} {π m n : I → I} {s t : Finset I}

local notation "V" => cw d π h m n
local notation "l" => link π h V

namespace Cornered

variable (H : Cornered d π h m n s)

include H

lemma d_le_two {i : I} (hi : i ∈ s) : d i ≤ 2 :=
  (single_le_sum H.d_nonneg hi).trans H.sum_d

lemma system : System d (weight π h V) l s := H.free.system H.d_nonneg H.pairing

lemma symm (i j : I) : l i j = l j i := link_symm H.pairing _ i j

omit H in
/-- The weights of a row without heavy pair. -/
lemma light {i : I} (hp : π i = i) (j : I) :
    V i j = if j = m i then min (2 - d i) 1 else if j = n i then max (1 - d i) 0 else 0 := by
  have e : 2 - d i - 1 = 1 - d i := by ring
  rw [cw, corner, room, ite_eq_left hp, e]

/-- The weights of a row outside its heavy pair. -/
lemma heavy {i : I} (hi : i ∈ s) (hp : π i ≠ i) (j : I) :
    V i j = if j = m i then 1 - h i - d i else 0 := by
  have h1 := H.d_nonneg i hi
  have h2 := H.pairing.nonneg i
  rw [cw, corner, room, ite_eq_right hp, min_eq_left (by linarith), max_eq_right (by linarith),
    ite_self]

/-- All pairs of `i` with `t` are with the row `k`. -/
lemma exists_exit (hts : t ⊆ s) {i k : I} (hi : i ∈ s) (hit : i ∉ t) {y : ℝ}
    (hl : ∀ x ∈ t, l i x = if x = k then y * V x i else 0) : ∃ k b, Exit l V t i y k b := by
  by_cases hk : k ∈ t ∧ V k i ≠ 0
  · have hki : k ≠ i := ne_of_mem_of_not_mem hk.1 hit
    refine ⟨k, V k i, .inl hk.1, H.free.nonneg k (hts hk.1) i hi hki,
      H.free.le_one k (hts hk.1) i hi hki, fun _ ↦ rfl, fun h ↦ absurd h hk.2, fun x hx ↦ ?_⟩
    rw [hl x hx]
    split_ifs with e
    exacts [by rw [e], rfl]
  · refine ⟨i, 0, .inr rfl, le_rfl, zero_le_one, fun h ↦ absurd rfl h, fun _ ↦ rfl,
      fun x hx ↦ ?_⟩
    rw [hl x hx, mul_zero, ite_self]
    split_ifs with e
    · subst e
      rw [not_not.mp fun h ↦ hk ⟨hx, h⟩, mul_zero]
    · rfl

lemma exit_heavy (hts : t ⊆ s) {i : I} (hi : i ∈ s) (hp : π i ≠ i) (hit : i ∉ t) (hpt : π i ∉ t) :
    ∃ k b, Exit l V t i (1 - h i - d i) k b := by
  refine H.exists_exit hts hi hit (k := m i) fun x hx ↦ ?_
  rw [link, ite_eq_right fun e ↦ hpt (by rwa [e]), H.heavy hi hp, ite_mul, zero_mul]

omit H in
lemma link_light {i x : I} (hp : π i = i) (hx : x ≠ i) : l i x = V i x * V x i := by
  rw [link, ite_eq_right fun e ↦ hx (by rw [← e, hp])]

lemma exit_light (hts : t ⊆ s) {i x₀ : I} (hi : i ∈ s) (hp : π i = i) (hit : i ∉ t) (hx₀ : x₀ ∉ t)
    (h0 : V i x₀ ≠ 0) : ∃ y k b, Chain.Corner (d i) (V i x₀) y ∧ Exit l V t i y k b := by
  have hl (x : I) (hx : x ∈ t) : l i x = V i x * V x i :=
    link_light hp (ne_of_mem_of_not_mem hx hit)
  by_cases h1 : x₀ = m i
  · obtain ⟨k, b, e⟩ := H.exists_exit hts hi hit (k := n i) (y := max (1 - d i) 0) fun x hx ↦ by
      rw [hl x hx, light hp, ite_eq_right fun e ↦ hx₀ (by rwa [h1, ← e]), ite_mul, zero_mul]
    exact ⟨_, k, b, .inl ⟨by rw [light hp, ite_eq_left h1], rfl⟩, e⟩
  · have h2 : x₀ = n i := by
      by_contra h2
      exact h0 (by rw [light hp, ite_eq_right h1, ite_eq_right h2])
    obtain ⟨k, b, e⟩ := H.exists_exit hts hi hit (k := m i) (y := min (2 - d i) 1) fun x hx ↦ by
      rw [hl x hx, light hp, ite_eq_right (c := x = n i) fun e ↦ hx₀ (by rwa [h2, ← e]),
        ite_mul, zero_mul]
    exact ⟨_, k, b, .inr ⟨by rw [light hp, ite_eq_right h1, ite_eq_left h2], rfl⟩, e⟩

omit H in
/-- A row that has its weights on two rows outside `t` has no pairs with `t`. -/
lemma closed_light {i x₀ x₁ : I} (hp : π i = i) (hit : i ∉ t) (hx₀ : x₀ ∉ t)
    (hx₁ : x₁ ∉ t) (h01 : x₀ ≠ x₁) (h0 : V i x₀ ≠ 0) (h1 : V i x₁ ≠ 0) :
    Chain.Corner (d i) (V i x₀) (V i x₁) ∧ ∀ x ∈ t, l i x = 0 := by
  have mem {x : I} (h : V i x ≠ 0) : x = m i ∨ x = n i ∧ x ≠ m i := by
    by_contra h'
    push Not at h'
    exact h (by rw [light hp, ite_eq_right h'.1, ite_eq_right fun e ↦ h'.1 (h'.2 e)])
  have zero (hm : m i ∉ t) (hn : n i ∉ t) (x : I) (hx : x ∈ t) : l i x = 0 := by
    rw [link_light hp (ne_of_mem_of_not_mem hx hit), light hp,
      ite_eq_right fun e ↦ hm (by rwa [← e]), ite_eq_right fun e ↦ hn (by rwa [← e]), zero_mul]
  rcases mem h0 with e0 | ⟨e0, e0'⟩ <;> rcases mem h1 with e1 | ⟨e1, e1'⟩
  · exact absurd (e0.trans e1.symm) h01
  · refine ⟨.inl ⟨?_, ?_⟩, zero (e0 ▸ hx₀) (e1 ▸ hx₁)⟩
    · rw [light hp, ite_eq_left e0]
    · rw [light hp, ite_eq_right e1', ite_eq_left e1]
  · refine ⟨.inr ⟨?_, ?_⟩, zero (e1 ▸ hx₁) (e0 ▸ hx₀)⟩
    · rw [light hp, ite_eq_right e0', ite_eq_left e0]
    · rw [light hp, ite_eq_left e1]
  · exact absurd (e0.trans e1.symm) h01

/-- The pairs of a row without heavy pair. -/
lemma start_light {i : I} (hi : i ∈ s) (hp : π i = i) : (∀ x ∈ s.erase i, l i x = 0) ∨
    ∃ x y j a k b, Chain.Corner (d i) x y ∧ j ∈ s.erase i ∧ a = V j i ∧ a ≠ 0 ∧ j ≠ k ∧
      (k ∈ s.erase i ∨ b = 0) ∧ 0 ≤ b ∧ b ≤ 1 ∧ (b ≠ 0 → b = V k i) ∧ (b = 0 → k = i) ∧
        ∀ z ∈ s.erase i, l i z = if z = j then x * a else if z = k then y * b else 0 := by
  have hl (x : I) (hx : x ∈ s.erase i) : l i x =
      (if x = m i then min (2 - d i) 1 else if x = n i then max (1 - d i) 0 else 0) * V x i := by
    rw [link_light hp (ne_of_mem_erase hx), light hp]
  by_cases hm : m i ∈ s.erase i ∧ V (m i) i ≠ 0
  · right
    -- The second row is `n i`, if there is a pair.
    have h1 := H.exists_exit (t := (s.erase i).erase (m i))
      (i := i) (k := n i) (y := max (1 - d i) 0)
      ((erase_subset _ _).trans (erase_subset _ _)) hi
      (fun h ↦ notMem_erase i s (mem_of_mem_erase h))
      fun x hx ↦ by
        rw [hl x (mem_of_mem_erase hx), ite_eq_right (ne_of_mem_erase hx), ite_mul, zero_mul]
    obtain ⟨k, b, e⟩ := h1
    have hk : m i ≠ k := by
      rintro rfl
      rcases e.mem with h | h
      · exact notMem_erase _ _ h
      · exact ne_of_mem_erase hm.1 (e.dead h)
    refine ⟨min (2 - d i) 1, max (1 - d i) 0, m i, V (m i) i, k, b, .inl ⟨rfl, rfl⟩, hm.1, rfl,
      hm.2, hk, e.mem.imp_left mem_of_mem_erase, e.nonneg, e.le_one, e.eq, e.dead, fun z hz ↦ ?_⟩
    by_cases h : z = m i
    · rw [ite_eq_left h, hl z hz, ite_eq_left h, h]
    · rw [ite_eq_right h, e.link z (mem_erase.mpr ⟨h, hz⟩)]
  have hm' (x : I) (hx : x ∈ s.erase i) (e : x = m i) : V x i = 0 := by
    by_contra h
    exact hm (e ▸ ⟨hx, h⟩)
  by_cases hn : n i ∈ s.erase i ∧ V (n i) i ≠ 0
  · right
    refine ⟨max (1 - d i) 0, min (2 - d i) 1, n i, V (n i) i, i, 0, .inr ⟨rfl, rfl⟩, hn.1, rfl,
      hn.2, ne_of_mem_erase hn.1, .inr rfl, le_rfl, zero_le_one, fun h ↦ absurd rfl h, fun _ ↦ rfl,
      fun z hz ↦ ?_⟩
    rw [hl z hz, mul_zero, ite_self]
    by_cases h1 : z = m i
    · rw [hm' z hz h1, mul_zero]
      split_ifs with h2
      · exact absurd (h2 ▸ hm' z hz h1) hn.2
      · rfl
    · rw [ite_eq_right h1]
      split_ifs with h2
      · rw [h2]
      · rw [zero_mul]
  · left
    intro x hx
    rw [hl x hx]
    split_ifs with h1 h2
    · rw [hm' x hx h1, mul_zero]
    · have : V x i = 0 := by
        by_contra h
        exact hn (h2 ▸ ⟨hx, h⟩)
      rw [this, mul_zero]
    · rw [zero_mul]

/-- The bound for a part of the rows. -/
lemma rest (ih : ∀ n < #s, n ≠ 0 → n ≠ 2 → Bound n I) (hts : t ⊂ s) :
    Chain.weak (∑ i ∈ t, d i) ≤ val d l t ∨ t = ∅ := by
  have hS := H.system.mono hts.subset
  have d0 (i : I) (hi : i ∈ t) := H.d_nonneg i (hts.subset hi)
  have hs := (sum_le_sum_of_subset_of_nonneg hts.subset fun i hi _ ↦ H.d_nonneg i hi).trans H.sum_d
  by_cases h0 : #t = 0
  · exact .inr (card_eq_zero.mp h0)
  by_cases h2 : #t = 2
  · exact .inl (le_val_of_card_two hS h2)
  · refine .inl (le_trans ?_ (ih _ (card_lt_card hts) h0 h2 d _ _ t hS rfl hs))
    exact Chain.weak_le (sum_nonneg d0) hs

lemma le_mul_rest (ih : ∀ n < #s, n ≠ 0 → n ≠ 2 → Bound n I) (hts : t ⊂ s) {σ x : ℝ} (σ0 : 0 ≤ σ)
    (hs : σ + ∑ i ∈ t, d i ≤ 2) (hx : 2 - σ ≤ x) : 2 - σ - ∑ i ∈ t, d i ≤ x * val d l t := by
  rcases H.rest ih hts with h | rfl
  · have h0 := sum_nonneg fun i hi ↦ H.d_nonneg i (hts.subset hi)
    exact le_mul_of_bounds σ0 h0 hs ((Chain.weak_le σ0 (by linarith)).trans hx) h
  · simpa [val_empty] using hx

/-- The sum of the weights, if two rows are outside `t`. -/
lemma sum_le_two (hts : t ⊆ s) {u v j k : I} {a b : ℝ} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v)
    (hut : u ∉ t) (hvt : v ∉ t) (ha : a ≠ 0 → a = V j u) (hb : b ≠ 0 → b = V k v) (x : I)
    (hx : x ∈ t) : d x + (if x = j then a else 0) + (if x = k then b else 0) +
      ∑ y ∈ t.erase x, weight π h V x y ≤ 2 := by
  have hS := H.system
  have hxu : x ≠ u := ne_of_mem_of_not_mem hx hut
  have hxv : x ≠ v := ne_of_mem_of_not_mem hx hvt
  have h1 : ∑ y ∈ insert u (insert v (t.erase x)), weight π h V x y ≤
      ∑ y ∈ s.erase x, weight π h V x y := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ ↦
      hS.weight_nonneg x (hts hx) y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
    exact insert_subset (mem_erase.mpr ⟨hxu.symm, hu⟩) (insert_subset
      (mem_erase.mpr ⟨hxv.symm, hv⟩) (erase_subset_erase x hts))
  rw [sum_insert (by
      rw [mem_insert]
      exact not_or.mpr ⟨huv, fun h ↦ hut (mem_of_mem_erase h)⟩),
    sum_insert fun h ↦ hvt (mem_of_mem_erase h)] at h1
  have h2 := hS.sum_le x (hts hx)
  have le {u : I} (hu : u ∈ s) (hxu : x ≠ u) : V x u ≤ weight π h V x u := by
    unfold weight
    split_ifs
    · linarith [H.free.le_one x (hts hx) u hu hxu, H.pairing.nonneg x]
    · exact le_rfl
  have key {j u : I} {a : ℝ} (hu : u ∈ s) (hxu : x ≠ u) (ha : a ≠ 0 → a = V j u) :
      (if x = j then a else 0) ≤ weight π h V x u := by
    have h0 := H.free.nonneg x (hts hx) u hu hxu
    refine le_trans ?_ (le hu hxu)
    split_ifs with e
    · by_cases h : a = 0
      · rwa [h]
      · rw [ha h, e]
    · exact h0
  linarith [key hu hxu ha, key hv hxv hb]

/-- **A chain, the next row or heavy pair, and the other rows.** -/
lemma attach (ih : ∀ n < #s, n ≠ 0 → n ≠ 2 → Bound n I) {c : Chain} {σ : ℝ} (hc : c.Fit σ)
    (σ0 : 0 ≤ σ) (hts : t ⊆ s) (hπt : ∀ x ∈ t, π x ∈ t) (hs : σ + ∑ i ∈ t, d i ≤ 2)
    (hh : ∀ j ∈ t, π j ≠ j → ((c.step (d j) (1 - h j - d j) 1).step (d (π j)) (1 + h j)
      (1 - h j - d (π j))).Good (σ + d j + d (π j)))
    {x₀ x₁ j k : I} {b : ℝ} (hx₀ : x₀ ∈ s) (hx₁ : x₁ ∈ s) (hx₀t : x₀ ∉ t) (hx₁t : x₁ ∉ t)
    (hj : j ∈ t) (h0 : V j x₀ ≠ 0) (hk : k ∈ t ∨ b = 0) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (hb : b ≠ 0 → b = V k x₁) (hb' : b = 0 → k = x₁) (h01 : k = j → x₀ ≠ x₁) :
    2 - σ - ∑ i ∈ t, d i ≤ c.value d l t j (V j x₀) k b := by
  have hjs := hts hj
  have dj := H.d_nonneg j hjs
  have sub : t.erase j ⊆ s := (erase_subset j t).trans hts
  have lt : #t < #s := card_lt_card ⟨hts, fun h ↦ hx₀t (h hx₀)⟩
  have cj := card_erase_add_one hj
  have hj' := notMem_erase j t
  have ssub {t' : Finset I} (h : t' ⊆ t) : t' ⊂ s :=
    ⟨h.trans hts, fun h' ↦ hx₀t (h (h' hx₀))⟩
  have dsum := add_sum_erase t d hj
  have rest0 := sum_nonneg fun i hi ↦ H.d_nonneg i (sub hi)
  have bk (hkj : k = j) : b ≠ 0 := fun h ↦ hx₁t (by rwa [← hb' h, hkj])
  have hxj : x₁ ≠ j := fun h ↦ hx₁t (h ▸ hj)
  by_cases hp : π j = j
  · by_cases hkj : k = j
    · subst hkj
      have hb1 := hb (bk rfl)
      obtain ⟨h1, h2⟩ := closed_light (t := t.erase k) hp hj'
        (fun h ↦ hx₀t (mem_of_mem_erase h)) (fun h ↦ hx₁t (mem_of_mem_erase h)) (h01 rfl) h0
        (hb1 ▸ bk rfl)
      rw [Chain.value_close H.symm c hj h2, hb1]
      have h3 := hc.step dj σ0 (by linarith) h1
      have := H.le_mul_rest ih (ssub (erase_subset k t)) (add_nonneg σ0 dj) (by linarith) h3.main
      linarith
    · obtain ⟨y, q, g, h1, e⟩ := H.exit_light sub hjs hp hj'
        (fun h ↦ hx₀t (mem_of_mem_erase h)) h0
      rw [Chain.value_step H.symm c hj (Ne.symm hkj) e.mem e.link]
      have h3 := hc.step dj σ0 (by linarith) h1
      have := h3.le_value (add_nonneg σ0 dj) (H.system.mono sub) hj'
        (fun h2 ↦ ih _ (by omega) (by omega) (by omega)) (by linarith) e.mem
        (hk.imp_left fun h ↦ mem_erase.mpr ⟨hkj, h⟩) e.nonneg e.le_one b0 b1
        (H.sum_le_two sub hjs hx₁ hxj.symm hj' (fun h ↦ hx₁t (mem_of_mem_erase h)) e.eq hb)
      linarith
  · have hqt := hπt j hj
    have hq := mem_erase.mpr ⟨hp, hqt⟩
    have hqs := hts hqt
    have hq' : π (π j) ≠ π j := by
      rw [H.pairing.invol]
      exact Ne.symm hp
    have hh' := hh j hj hp
    have hpi := H.pairing.symm j
    have only {i x : I} (hi : i ∈ s) (hi' : π i ≠ i) (hx : V i x ≠ 0) :
        x = m i ∧ V i x = 1 - h i - d i := by
      rw [H.heavy hi hi'] at hx ⊢
      by_cases e : x = m i
      · exact ⟨e, ite_eq_left e⟩
      · exact absurd (ite_eq_right e) hx
    obtain ⟨m0, e0⟩ := only hjs hp h0
    have hkj : j ≠ k := by
      rintro rfl
      have hb1 := hb (bk rfl)
      exact h01 rfl (m0.trans (only hjs hp (hb1 ▸ bk rfl)).1.symm)
    have dq := H.d_nonneg _ hqs
    have qsum := add_sum_erase (t.erase j) d hq
    have hxq : x₁ ≠ π j := fun h ↦ hx₁t (h ▸ hqt)
    have sub' : (t.erase j).erase (π j) ⊆ t := (erase_subset _ _).trans (erase_subset _ _)
    have cq := card_erase_add_one hq
    have hq'' := notMem_erase (π j) (t.erase j)
    rw [Chain.value_step H.symm c hj hkj (m := π j) (y := 1) (g := 1 + h j) (.inl hq) fun x hx ↦ by
      rw [link, H.heavy hjs hp, ite_eq_right (c := x = m j) fun e ↦ hx₀t (by
        rw [m0, ← e]
        exact mem_of_mem_erase hx), zero_mul, one_mul]
      simp only [eq_comm], e0]
    by_cases hkq : k = π j
    · subst hkq
      have hb0 : b ≠ 0 := fun h ↦ hxq (hb' h).symm
      have hb1 := hb hb0
      obtain ⟨m1, e1⟩ := only hqs hq' (hb1 ▸ hb0)
      rw [Chain.value_close H.symm _ hq fun x hx ↦ by
        rw [link, H.pairing.invol, ite_eq_right (ne_of_mem_erase (mem_of_mem_erase hx)).symm,
          H.heavy hqs hq', ite_eq_right fun e ↦ hx₁t (by
            rw [m1, ← e]
            exact sub' hx), zero_mul], hb1, e1, hpi]
      have := H.le_mul_rest ih (ssub sub') (add_nonneg (add_nonneg σ0 dj) dq) (by linarith)
        hh'.main
      linarith
    · obtain ⟨q, g, e⟩ := H.exit_heavy (sub'.trans hts) hqs hq' hq'' (by
        rw [H.pairing.invol]
        exact fun h ↦ hj' (mem_of_mem_erase h))
      rw [Chain.value_step H.symm _ hq (Ne.symm hkq) e.mem e.link, hpi]
      have := hh'.le_value (add_nonneg (add_nonneg σ0 dj) dq) (H.system.mono (sub'.trans hts)) hq''
        (fun h2 ↦ ih _ (by omega) (by omega) (by omega)) (by linarith) e.mem
        (hk.imp_left fun h ↦ mem_erase.mpr ⟨hkq, mem_erase.mpr ⟨hkj.symm, h⟩⟩)
        e.nonneg e.le_one b0 b1
        (H.sum_le_two (sub'.trans hts) hqs hx₁ hxq.symm hq'' (fun h ↦ hx₁t (sub' h)) e.eq hb)
      linarith

/-- The bound at a corner, if there is a heavy pair. -/
lemma bound_heavy (ih : ∀ n < #s, n ≠ 0 → n ≠ 2 → Bound n I) (h2 : #s ≠ 2) {i : I} (hi : i ∈ s)
    (hp : π i ≠ i) : 2 - ∑ i ∈ s, d i ≤ val d l s := by
  have hps := H.pairing.mem i hi
  have hpp : π (π i) = i := H.pairing.invol i
  have hp' : π (π i) ≠ π i := by
    rw [hpp]
    exact hp.symm
  have hpe := mem_erase.mpr ⟨hp, hps⟩
  have hpi := H.pairing.symm i
  obtain ⟨t, ht⟩ : ∃ t, t = (s.erase i).erase (π i) := ⟨_, rfl⟩
  have hts : t ⊆ s := ht ▸ (erase_subset _ _).trans (erase_subset _ _)
  have hit : i ∉ t := ht ▸ fun h ↦ notMem_erase i s (mem_of_mem_erase h)
  have hpt : π i ∉ t := ht ▸ notMem_erase _ _
  have hπt (x : I) (hx : x ∈ t) : π x ∈ t := by
    rw [ht]
    refine mem_erase.mpr ⟨fun h ↦ hit ?_, mem_erase.mpr ⟨fun h ↦ hpt ?_, H.pairing.mem x (hts hx)⟩⟩
    · rwa [← hpp, ← h, H.pairing.invol]
    · rwa [← h, H.pairing.invol]
  have hsum : d i + (d (π i) + ∑ x ∈ t, d x) = ∑ x ∈ s, d x := by
    rw [ht, add_sum_erase _ _ hpe, add_sum_erase _ _ hi]
  have hs := H.sum_d
  have di := H.d_nonneg i hi
  have dp := H.d_nonneg _ hps
  have h0 := H.pairing.nonneg i
  have h1 := H.pairing.le i hi hp
  have h1' := H.pairing.le _ hps hp'
  rw [hpi] at h1'
  obtain ⟨k, b, e⟩ := H.exit_heavy hts hi hp hit hpt
  obtain ⟨q, g, e'⟩ := H.exit_heavy hts hps hp' hpt (by rwa [hpp])
  rw [hpi] at e'
  have hpk : π i ≠ k := by
    rintro h
    rcases e.mem with h' | h'
    · exact hpt (h ▸ h')
    · exact hp (h.trans (e.dead h'))
  have key : val d l s = (Chain.pair (d i) (d (π i)) (h i)).value d l t q g k b := by
    rw [Chain.value_row H.symm hi hpk (x := 1) (a := 1 + h i) (.inl hpe)
      (e.mem.imp_left fun h ↦ mem_erase.mpr ⟨ne_of_mem_of_not_mem h hit, hts h⟩) fun z hz ↦ ?_,
      Chain.value_step H.symm _ hpe hpk (ht ▸ e'.mem) (ht ▸ e'.link), ht, Chain.pair]
    by_cases hz' : z = π i
    · rw [ite_eq_left hz', hz', link, ite_eq_left rfl, one_mul]
    · rw [ite_eq_right hz', e.link z (ht ▸ mem_erase.mpr ⟨hz', hz⟩)]
  have hh {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ha : h i + a ≤ 1) (hb : h i + b ≤ 1)
      (hab : a + b = d i + d (π i)) (j : I) (hj : j ∈ t) (hj' : π j ≠ j) :
      (((Chain.pair a b (h i)).step (d j) (1 - h j - d j) 1).step (d (π j)) (1 + h j)
        (1 - h j - d (π j))).Good (a + b + d j + d (π j)) := by
    have h3 := H.pairing.le _ (hts (hπt j hj)) (by
      rw [H.pairing.invol]
      exact hj'.symm)
    rw [H.pairing.symm] at h3
    have h4 := sum_le_sum_of_subset_of_nonneg (f := d) (insert_subset hj
      (singleton_subset_iff.mpr (hπt j hj))) fun x hx _ ↦ H.d_nonneg x (hts hx)
    rw [sum_pair hj'.symm] at h4
    exact Chain.good_pair_pair a0 b0 (H.d_nonneg j (hts hj)) (H.d_nonneg _ (hts (hπt j hj))) h0
      (H.pairing.nonneg j) ha hb (H.pairing.le j (hts hj) hj') h3 (by linarith)
  rw [key]
  by_cases hg : g = 0
  · by_cases hb : b = 0
    · -- The heavy pair has no pairs with the other rows.
      rcases H.rest ih ⟨hts, fun h ↦ hit (h hi)⟩ with h3 | h3
      · have h4 : Chain.weak (d i + d (π i)) ≤ (Chain.pair (d i) (d (π i)) (h i)).A := by
          simp only [Chain.pair, Chain.step, Chain.row]
          rcases le_total (d i) (d (π i)) with h4 | h4
          · rw [add_comm]
            linarith [Chain.weak_add_le di h4 (by linarith)]
          · linarith [Chain.weak_add_le dp h4 (by linarith)]
        have := le_mul_of_bounds (add_nonneg di dp)
          (sum_nonneg fun x hx ↦ H.d_nonneg x (hts hx)) (by linarith) h4 h3
        simp only [Chain.value, hg, hb, zero_mul, sub_zero, ite_self, add_zero]
        linarith
      · have h4 := card_erase_add_one hpe
        have h5 := card_erase_add_one hi
        rw [← ht, h3, card_empty] at h4
        omega
    · rw [← Chain.value_symm, Chain.pair_symm, e.eq hb]
      have := H.attach ih (Chain.fit_pair dp di h0 h1' h1) (add_nonneg dp di) hts hπt
        (by linarith) (hh dp di h1' h1 (add_comm _ _)) hi hps hit hpt (e.mem.resolve_right hb)
        (e.eq hb ▸ hb) e'.mem e'.nonneg e'.le_one e'.eq e'.dead fun _ ↦ hp.symm
      linarith
  · rw [e'.eq hg]
    have := H.attach ih (Chain.fit_pair di dp h0 h1 h1') (add_nonneg di dp) hts hπt
      (by linarith) (hh di dp h1 h1' rfl) hps hi hpt hit (e'.mem.resolve_right hg)
      (e'.eq hg ▸ hg) e.mem e.nonneg e.le_one e.eq e.dead fun _ ↦ hp
    linarith

/-- The bound at a corner, if there is no heavy pair. -/
lemma bound_light (ih : ∀ n < #s, n ≠ 0 → n ≠ 2 → Bound n I) (hp : ∀ i ∈ s, π i = i) {i : I}
    (hi : i ∈ s) : 2 - ∑ i ∈ s, d i ≤ val d l s := by
  have hsum := add_sum_erase s d hi
  have hs := H.sum_d
  have di := H.d_nonneg i hi
  have hit := notMem_erase i s
  rcases H.start_light hi (hp i hi) with h0 | ⟨x, y, j, a, k, b, hc, hj, rfl, ha, hjk, hk, b0, b1,
    hb, hb', hl⟩
  · have := H.le_mul_rest ih (erase_ssubset hi) di (by linarith) le_rfl
    rw [val_eq H.symm hi, expand, sum_eq_zero (s := s.erase i) fun x hx ↦ by
      rw [h0 x hx, zero_mul], sub_zero]
    linarith
  · rw [Chain.value_row H.symm hi hjk (.inl hj) hk hl]
    have := H.attach ih (Chain.fit_row di (H.d_le_two hi) hc) di (erase_subset i s)
      (fun x hx ↦ by rwa [hp x (mem_of_mem_erase hx)]) (by linarith)
      (fun j hj hj' ↦ absurd (hp j (mem_of_mem_erase hj)) hj') hi hi hit hit hj ha hk b0 b1 hb hb'
      fun h ↦ absurd h.symm hjk
    linarith

end Cornered

end Cornered

/-- **The bound for one row and for at least three rows.** -/
theorem bound (n : ℕ) (h0 : n ≠ 0) (h2 : n ≠ 2) : Bound n I := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d W l s hS hn hs
    subst hn
    obtain ⟨i, hi⟩ := card_ne_zero.mp h0
    have : Nonempty I := ⟨i⟩
    obtain ⟨π, h, m, n, hπ, hV, le⟩ := exists_corner hS fun i hi ↦
      (single_le_sum hS.d_nonneg hi).trans hs
    have H : Cornered d π h m n s := ⟨hS.d_nonneg, hs, hπ, hV⟩
    refine le_trans ?_ le
    by_cases hp : ∀ i ∈ s, π i = i
    · exact H.bound_light ih hp hi
    · push Not at hp
      obtain ⟨i, hi, hp⟩ := hp
      exact H.bound_heavy ih h2 hi hp

end ClearRows.Blocked

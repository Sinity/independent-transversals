module

public import MoreTransversals.Root
public import MoreTransversals.Pair

@[expose] public section

/-!
# The root: labels with two blockers
-/

namespace MoreTransversals

open Finset Function
open ConstantTen (deg sum_deg Closed bl mem_bl bl_eq_empty)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable section

variable {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {D : Finset ι} {X : ι → κ}
  {F : Finset (ι → κ)} {i j l m : ι} {a : κ} {u : ι × κ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem card_dep {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (A : α → Prop)
    [DecidablePred A] (B : α → Finset β) :
    (#{p : α × β | A p.1 ∧ p.2 ∈ B p.1} : ℝ) = ∑ a, if A a then (#(B a) : ℝ) else 0 := by
  simp only [card_filter, Nat.cast_sum]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases h : A a
  · simp [h]
  · simp [h]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem pairWeight_comm (u : ι × κ) (j l : ι) : pairWeight G d u j l = pairWeight G d u l j := by
  unfold pairWeight
  congr 1
  ring

variable (G D X u) in
/-- A single `p.1` of row `j` with the blocker `l`, and a compatible free label of row `l`. -/
def near (j l : ι) : Finset (κ × κ) :=
  {p | (p.1 ∈ sg G D X u j ∧ bl G X (j, p.1) = {l}) ∧ p.2 ∈ comp G X u (j, p.1) l}

variable (G D X u) in
/-- A single of row `j` with the blocker `m ≠ l`, and its completions. -/
def away (j l m : ι) : Finset (κ × (κ × κ)) :=
  {p | (p.1 ∈ sg G D X u j ∧ bl G X (j, p.1) = {m} ∧ m ≠ l) ∧ p.2 ∈ comps G X u (j, p.1) l m}

theorem sum_PP (j l : ι) : ∑ c ∈ sg G D X u j, 1 / (d : ℝ) * PP G d X u j l c =
    2 * ((#(near G D X u j l) : ℝ) / d ^ 2) + ∑ m, (#(away G D X u j l m) : ℝ) / d ^ 3 := by
  have e1 : (#(near G D X u j l) : ℝ) = ∑ c, if c ∈ sg G D X u j ∧ bl G X (j, c) = {l} then
      (#(comp G X u (j, c) l) : ℝ) else 0 :=
    card_dep (fun c ↦ c ∈ sg G D X u j ∧ bl G X (j, c) = {l}) fun c ↦ comp G X u (j, c) l
  have e2 (m) : (#(away G D X u j l m) : ℝ) = ∑ c, if c ∈ sg G D X u j ∧ bl G X (j, c) = {m} ∧
      m ≠ l then (#(comps G X u (j, c) l m) : ℝ) else 0 :=
    card_dep (fun c ↦ c ∈ sg G D X u j ∧ bl G X (j, c) = {m} ∧ m ≠ l)
      fun c ↦ comps G X u (j, c) l m
  simp only [e1, e2, sum_div, mul_sum]
  have e0 (f : κ → ℝ) : ∑ c ∈ sg G D X u j, f c = ∑ c, if c ∈ sg G D X u j then f c else 0 := by
    rw [sum_ite_mem, univ_inter]
  rw [sum_comm, ← sum_add_distrib, e0]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases hc : c ∈ sg G D X u j
  swap
  · simp [hc]
  obtain ⟨m, -, hm⟩ := (mem_filter.1 hc).2.2
  rw [ite_eq_left hc, PP_eq hm, sum_eq_single m]
  · by_cases hml : m = l
    · subst hml
      simp only [hc, hm, true_and, ite_true, ne_eq, not_true_eq_false, and_false, ite_false]
      ring
    · have : ¬ ({m} : Finset ι) = {l} := by simpa using hml
      simp only [hc, hm, true_and, ite_true, ne_eq, hml, not_false_eq_true, this, ite_false]
      ring
  · intro m' _ hm'
    have : ¬ ({m} : Finset ι) = {m'} := by simpa using hm'.symm
    simp [hm, this]
  · simp

section

variable (h : Closed G d F)
include h

/-- The steps with three helpers for the singles of row `j`. -/
theorem steps_away (hX : X ∈ F) (hi : i ∈ D) (hj : j ∉ D) (hl : l ∉ D) (hjl : j ≠ l)
    (hu : bl G X (i, a) = {j, l}) (m : ι) :
    (#(away G D X (i, a) j l m) : ℝ) * (pairWeight G d (i, a) j l / (d : ℝ) ^ 3) ≤
      ∑ Y ∈ arrive F D X i a, (if ((j ≠ i ∧ l ≠ i ∧ m ≠ i ∧ j ≠ l) ∧ m ≠ j ∧ m ≠ l ∧
        Same {i, j, l, m} X Y) ∧ G.Adj (i, Y i) (j, X j) ∧ G.Adj (i, Y i) (l, X l) ∧
          G.Adj (j, Y j) (m, X m) then pairWeight G d (i, Y i) j l / (d : ℝ) ^ 3 else 0) := by
  have hij : j ≠ i := fun e ↦ hj (e ▸ hi)
  have hil : l ≠ i := fun e ↦ hl (e ▸ hi)
  have facts : ∀ p ∈ away G D X (i, a) j l m, m ∉ D ∧ m ≠ j ∧ m ≠ l ∧
      bl G X (j, p.1) = {m} := by
    intro p hp
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := (mem_filter.1 hp).2
    obtain ⟨m', hm', h4⟩ := (mem_filter.1 h1).2.2
    have : m = m' := by rw [h2, singleton_inj] at h4; exact h4
    exact ⟨this ▸ hm', fun e ↦ h.self_notMem X (j, p.1) (by rw [h2, e]; simp), h3, h2⟩
  refine sum_ge_of_inj (fun Y _ ↦ part3_term_nonneg h j l m) _
    (fun p ↦ update (update (update (update X m p.2.2) l p.2.1) j p.1) i a)
      (fun p hp q _ e ↦ ?_) fun p hp ↦ ?_
  · obtain ⟨hmD, hmj, hml, -⟩ := facts p hp
    have hmi : m ≠ i := fun e ↦ hmD (e ▸ hi)
    have e1 := congrFun e j
    have e2 := congrFun e l
    have e3 := congrFun e m
    simp only [ne_eq, hij, hil, hmi, hmj, hml, hjl.symm, not_false_eq_true, update_of_ne,
      update_self] at e1 e2 e3
    exact Prod.ext e1 (Prod.ext e2 e3)
  · obtain ⟨hmD, hmj, hml, hm⟩ := facts p hp
    have hmi : m ≠ i := fun e ↦ hmD (e ▸ hi)
    obtain ⟨⟨h1, -, -⟩, h5⟩ := (mem_filter.1 hp).2
    have huc := (mem_filter.1 h1).2.1
    simp only [comps, comp, fr, mem_filter, mem_product, mem_univ, true_and] at h5
    obtain ⟨⟨⟨⟨z1, z2⟩, z3⟩, ⟨q1, q2⟩, q3⟩, hzq⟩ := h5
    have hY1 := put h hX (bl_eq_empty.1 q1)
    have hY2 := put h hY1 (j := l) (c := p.2.1)
      (unblocked_update hzq fun k _ ↦ bl_eq_empty.1 z1 k)
    have hY3 := put h hY2 (j := j) (c := p.1) (unblocked_update z3 fun k _ ↦ by
      by_cases e : k = m
      · subst e; simpa using q3
      · rw [update_of_ne e]; exact not_adj_of_bl hm.subset (by simpa using e))
    have hY4 := put h hY3 (j := i) (c := a) (unblocked_update huc fun k hk ↦ by
      by_cases e : k = l
      · subst e; simpa using z2
      rw [update_of_ne e]
      by_cases e' : k = m
      · subst e'; simpa using q2
      rw [update_of_ne e']
      exact not_adj_of_bl hu.subset (by simp [hk, e]))
    refine ⟨mem_filter.2 ⟨hY4, by simp,
      ((((Kept.refl _).put hmD _).put hl _).put hj _).root a⟩, ?_⟩
    have a1 : G.Adj (i, a) (j, X j) := mem_bl.1 (by simp [hu])
    have a2 : G.Adj (i, a) (l, X l) := mem_bl.1 (by simp [hu])
    have a3 : G.Adj (j, p.1) (m, X m) := mem_bl.1 (by simp [hm])
    have hs : Same {i, j, l, m} X
        (update (update (update (update X m p.2.2) l p.2.1) j p.1) i a) := fun k hk ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hk
      rw [update_of_ne hk.1, update_of_ne hk.2.1, update_of_ne hk.2.2.1, update_of_ne hk.2.2.2]
    rw [ite_eq_left]
    · simp
    · exact ⟨⟨⟨hij, hil, hmi, hjl⟩, hmj, hml, hs⟩, by simpa using a1, by simpa using a2,
        by simpa [hij] using a3⟩

/-- The steps with two helpers. -/
theorem steps_pairs (hX : X ∈ F) (hi : i ∈ D) (hj : j ∉ D) (hl : l ∉ D) (hjl : j ≠ l)
    (hu : bl G X (i, a) = {j, l}) :
    ((#(prs G X (i, a) j l) : ℝ) + #(near G D X (i, a) j l) + #(near G D X (i, a) l j)) *
      (2 * pairWeight G d (i, a) j l / (d : ℝ) ^ 2) ≤
        ∑ Y ∈ arrive F D X i a, part2 G d i X Y := by
  have hij : j ≠ i := fun e ↦ hj (e ▸ hi)
  have hil : l ≠ i := fun e ↦ hl (e ▸ hi)
  let E : Finset (κ × κ) := {p | p ∈ prs G X (i, a) j l ∨ p ∈ near G D X (i, a) j l ∨
    p.swap ∈ near G D X (i, a) l j}
  have hE : (#(prs G X (i, a) j l) : ℝ) + #(near G D X (i, a) j l) + #(near G D X (i, a) l j) =
      #E := by
    have e1 : #(near G D X (i, a) l j) = #{p : κ × κ | p.swap ∈ near G D X (i, a) l j} :=
      card_equiv (Equiv.prodComm κ κ) fun p ↦ by simp
    have d1 : Disjoint (prs G X (i, a) j l) (near G D X (i, a) j l) := by
      refine disjoint_left.2 fun p hp hq ↦ ?_
      have h1 := (mem_filter.1 (mem_product.1 (mem_filter.1 hp).1).1).2.1
      rw [(mem_filter.1 hq).2.1.2] at h1
      simp at h1
    have d2 : Disjoint (prs G X (i, a) j l ∪ near G D X (i, a) j l)
        ({p : κ × κ | p.swap ∈ near G D X (i, a) l j} : Finset (κ × κ)) := by
      refine disjoint_left.2 fun p hp hq ↦ ?_
      have h2 := (mem_filter.1 (mem_filter.1 hq).2).2.1.2
      have h3 : bl G X (l, p.2) = ∅ := by
        rcases mem_union.1 hp with hp | hp
        · exact (mem_filter.1 (mem_product.1 (mem_filter.1 hp).1).2).2.1
        · exact (mem_filter.1 (mem_filter.1 (mem_filter.1 hp).2.2).1).2.1
      rw [show (l, p.swap.1) = (l, p.2) from rfl, h3] at h2
      exact absurd h2.symm (singleton_nonempty j).ne_empty
    rw [e1]
    norm_cast
    rw [← card_union_of_disjoint d1, ← card_union_of_disjoint d2]
    congr 1
    ext p
    simp [E]
  rw [hE]
  refine sum_ge_of_inj (fun Y _ ↦ part2_nonneg h) _
    (fun p ↦ update (update (update X j p.1) l p.2) i a) (fun p _ q _ e ↦ ?_) fun p hp ↦ ?_
  · have e1 := congrFun e j
    have e2 := congrFun e l
    simp only [ne_eq, hij, hil, hjl, not_false_eq_true, update_of_ne, update_self] at e1 e2
    exact Prod.ext e1 e2
  -- the two helpers can be written in one of the two orders
  have key : update (update X j p.1) l p.2 ∈ F ∧ ¬ G.Adj (i, a) (j, p.1) ∧
      ¬ G.Adj (i, a) (l, p.2) := by
    simp only [E, mem_filter, mem_univ, true_and] at hp
    rcases hp with hp | hp | hp
    · simp only [prs, fr, mem_filter, mem_product, mem_univ, true_and] at hp
      obtain ⟨⟨⟨b1, b2⟩, c1, c2⟩, hbc⟩ := hp
      exact ⟨put h (put h hX (bl_eq_empty.1 b1)) (unblocked_update (fun e ↦ hbc e.symm)
        fun k _ ↦ bl_eq_empty.1 c1 k), b2, c2⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_filter.1 hp).2
      simp only [comp, fr, mem_filter, mem_univ, true_and] at h3
      refine ⟨?_, (mem_filter.1 h1).2.1, h3.1.2⟩
      rw [update_comm hjl]
      exact put h (put h hX (bl_eq_empty.1 h3.1.1)) (unblocked_update h3.2 fun k hk ↦
        not_adj_of_bl h2.subset (by simpa using hk))
    · obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_filter.1 hp).2
      simp only [comp, fr, mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at h1 h2 h3
      refine ⟨?_, h3.1.2, (mem_filter.1 h1).2.1⟩
      exact put h (put h hX (bl_eq_empty.1 h3.1.1)) (unblocked_update h3.2 fun k hk ↦
        not_adj_of_bl h2.subset (by simpa using hk))
  obtain ⟨hY, b2, c2⟩ := key
  have hY' := put h hY (j := i) (c := a) (unblocked_update c2 fun k hk ↦ by
    by_cases e : k = j
    · subst e; simpa using b2
    · rw [update_of_ne e]; exact not_adj_of_bl hu.subset (by simp [hk, e]))
  refine ⟨mem_filter.2 ⟨hY', by simp, (((Kept.refl _).put hj _).put hl _).root a⟩, ?_⟩
  set Y := update (update (update X j p.1) l p.2) i a
  have hYi : Y i = a := by simp [Y]
  have a1 : G.Adj (i, a) (j, X j) := mem_bl.1 (by simp [hu])
  have a2 : G.Adj (i, a) (l, X l) := mem_bl.1 (by simp [hu])
  have hs : Same {i, j, l} X Y := fun k hk ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hk
    simp only [Y]
    rw [update_of_ne hk.1, update_of_ne hk.2.2, update_of_ne hk.2.1]
  have hs' : Same {i, l, j} X Y := by rwa [pair_comm l j]
  let g : ι → ι → ℝ := fun j l ↦ if (j ≠ i ∧ l ≠ i ∧ j ≠ l ∧ Same {i, j, l} X Y) ∧
    G.Adj (i, Y i) (j, X j) ∧ G.Adj (i, Y i) (l, X l) then
      pairWeight G d (i, Y i) j l / (d : ℝ) ^ 2 else 0
  have t (j l : ι) : 0 ≤ g j l := part2_term_nonneg h j l
  have b1 : ∑ l, g j l + ∑ j, g l j ≤ part2 G d i X Y :=
    add_le_sum (f := fun j ↦ ∑ l, g j l) (fun j _ ↦ sum_nonneg fun l _ ↦ t j l) (mem_univ j)
      (mem_univ l) hjl
  have b3 : g j l ≤ ∑ l, g j l := single_le_sum (fun l _ ↦ t j l) (mem_univ l)
  have b4 : g l j ≤ ∑ j, g l j := single_le_sum (fun j _ ↦ t l j) (mem_univ j)
  simp only [g, hYi] at b1 b3 b4
  rw [ite_eq_left ⟨⟨hij, hil, hjl, hs⟩, a1, a2⟩] at b3
  rw [ite_eq_left ⟨⟨hil, hij, hjl.symm, hs'⟩, a2, a1⟩, pairWeight_comm (i, a) l j] at b4
  refine le_trans ?_ b1
  have e : 2 * pairWeight G d (i, a) j l / (d : ℝ) ^ 2 =
    pairWeight G d (i, a) j l / (d : ℝ) ^ 2 + pairWeight G d (i, a) j l / (d : ℝ) ^ 2 := by ring
  rw [e]
  exact add_le_add b3 b4

/-- **Two blockers.** -/
theorem root_two (hX : X ∈ F) (hi : i ∈ D) (hj : j ∉ D) (hl : l ∉ D) (hjl : j ≠ l)
    (hu : bl G X (i, a) = {j, l}) : 2 - L3 G d D X j - L3 G d D X l ≤
      ∑ Y ∈ arrive F D X i a, part2 G d i X Y + ∑ Y ∈ arrive F D X i a, part3 G d i X Y := by
  have h1 := steps_pairs h hX hi hj hl hjl hu
  have h2 := pair_count (X := X) (u := (i, a)) h hj hl hjl
  rw [sum_PP, sum_PP] at h2
  have h3 := sum_le_sum fun m (_ : m ∈ (univ : Finset ι)) ↦ steps_away h hX hi hj hl hjl hu m
  have h4 := sum_le_sum fun m (_ : m ∈ (univ : Finset ι)) ↦
    steps_away h hX hi hl hj hjl.symm (by rw [hu, pair_comm]) m
  rw [sum_comm] at h3 h4
  have h5 := (add_le_add h3 h4).trans (le_of_eq sum_add_distrib.symm)
  have h6 := h5.trans (sum_le_sum (g := fun Y ↦ part3 G d i X Y) fun Y _ ↦
    (add_le_add
      (single_le_sum (f := fun l' ↦ ∑ m, (if ((j ≠ i ∧ l' ≠ i ∧ m ≠ i ∧ j ≠ l') ∧ m ≠ j ∧ m ≠ l' ∧
        Same {i, j, l', m} X Y) ∧ G.Adj (i, Y i) (j, X j) ∧ G.Adj (i, Y i) (l', X l') ∧
          G.Adj (j, Y j) (m, X m) then pairWeight G d (i, Y i) j l' / (d : ℝ) ^ 3 else 0))
        (fun l' _ ↦ sum_nonneg fun m _ ↦ part3_term_nonneg h j l' m) (mem_univ l))
      (single_le_sum (f := fun l' ↦ ∑ m, (if ((l ≠ i ∧ l' ≠ i ∧ m ≠ i ∧ l ≠ l') ∧ m ≠ l ∧ m ≠ l' ∧
        Same {i, l, l', m} X Y) ∧ G.Adj (i, Y i) (l, X l) ∧ G.Adj (i, Y i) (l', X l') ∧
          G.Adj (l, Y l) (m, X m) then pairWeight G d (i, Y i) l l' / (d : ℝ) ^ 3 else 0))
        (fun l' _ ↦ sum_nonneg fun m _ ↦ part3_term_nonneg h l l' m) (mem_univ j))).trans
      (add_le_sum (f := fun j' ↦ ∑ l', ∑ m, (if ((j' ≠ i ∧ l' ≠ i ∧ m ≠ i ∧ j' ≠ l') ∧ m ≠ j' ∧
        m ≠ l' ∧ Same {i, j', l', m} X Y) ∧ G.Adj (i, Y i) (j', X j') ∧ G.Adj (i, Y i) (l', X l') ∧
          G.Adj (j', Y j') (m, X m) then pairWeight G d (i, Y i) j' l' / (d : ℝ) ^ 3 else 0))
        (fun j' _ ↦ sum_nonneg fun l' _ ↦ sum_nonneg fun m _ ↦ part3_term_nonneg h j' l' m)
          (mem_univ j) (mem_univ l) hjl))
  rw [pairWeight_comm (i, a) l j] at h6
  refine h2.trans (le_trans (le_of_eq ?_) (add_le_add h1 h6))
  rw [← sum_mul, ← sum_mul, ← sum_div, ← sum_div]
  ring

end

end

end MoreTransversals

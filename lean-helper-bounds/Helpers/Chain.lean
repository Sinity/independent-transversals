import Mathlib

/-!
# Chains modulo two on independent sets

A chain is a function from finite sets of labels to `ZMod 2`. `Obs G S b` says that the
independence complex of `G` on `S` has a cycle on faces with `b` labels that does not bound.
The pivot lemma removes a label, one of its neighbours and the neighbours of both.
-/

namespace Helpers

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The boundary. The empty face is included. -/
def bd (c : Finset V → ZMod 2) (τ : Finset V) : ZMod 2 :=
  ∑ v, if v ∈ τ then 0 else c (insert v τ)

omit [Fintype V] [DecidableEq V] in
theorem two_same (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

theorem bd_add (c e : Finset V → ZMod 2) : bd (c + e) = bd c + bd e := by
  funext τ
  simp only [bd, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun v _ ↦ by split_ifs <;> simp

theorem bd_zero : bd (0 : Finset V → ZMod 2) = 0 := by
  funext τ
  simp [bd]

theorem bd_sum {α : Type*} (s : Finset α) (c : α → Finset V → ZMod 2) :
    bd (∑ i ∈ s, c i) = ∑ i ∈ s, bd (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bd_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, bd_add, ih]

theorem bd_ne {c : Finset V → ZMod 2} {τ : Finset V} (h : bd c τ ≠ 0) :
    ∃ v ∉ τ, c (insert v τ) ≠ 0 := by
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases h1 : v ∈ τ
  · simp [h1] at hv
  · exact ⟨v, h1, by simpa [h1] using hv⟩

theorem bd_bd (c : Finset V → ZMod 2) : bd (bd c) = 0 := by
  funext τ
  have e : bd (bd c) τ = ∑ p : V × V, if p.1 ∈ τ ∨ p.2 ∈ τ ∨ p.1 = p.2 then 0 else
      c (insert p.2 (insert p.1 τ)) := by
    rw [Fintype.sum_prod_type]
    simp only [bd]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ τ
    · simp [hv]
    · rw [if_neg hv]
      refine sum_congr rfl fun w _ ↦ ?_
      by_cases h1 : w ∈ τ
      · simp [h1]
      by_cases h2 : v = w
      · simp [h2]
      · simp [hv, h1, h2, Ne.symm h2]
  rw [e]
  refine sum_involution (fun p _ ↦ (p.2, p.1)) (fun p _ ↦ ?_) (fun p _ hp ↦ ?_)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ rfl)
  · by_cases h : p.1 ∈ τ ∨ p.2 ∈ τ ∨ p.1 = p.2
    · have h' : p.2 ∈ τ ∨ p.1 ∈ τ ∨ p.2 = p.1 := by tauto
      simp only [h, h', if_true, add_zero]
    · have h' : ¬ (p.2 ∈ τ ∨ p.1 ∈ τ ∨ p.2 = p.1) := by tauto
      simp only [h, h', if_false]
      rw [insert_comm]
      exact two_same _
  · intro h
    have : p.1 = p.2 := (congrArg Prod.fst h).symm
    simp [this] at hp

/-- `G` has no edge inside `τ`. -/
def Ind (G : SimpleGraph V) (τ : Finset V) : Prop := ∀ x ∈ τ, ∀ y ∈ τ, ¬ G.Adj x y

omit [Fintype V] [DecidableEq V] in
theorem Ind.mono {G : SimpleGraph V} {σ τ : Finset V} (h : Ind G τ) (hs : σ ⊆ τ) : Ind G σ :=
  fun x hx y hy ↦ h x (hs hx) y (hs hy)

/-- Chains on independent faces of `S` with `b` labels. -/
def On (G : SimpleGraph V) (S : Finset V) (b : ℕ) (c : Finset V → ZMod 2) : Prop :=
  ∀ τ, c τ ≠ 0 → #τ = b ∧ τ ⊆ S ∧ Ind G τ

/-- A cycle on faces with `b` labels that does not bound. -/
def Obs (G : SimpleGraph V) (S : Finset V) (b : ℕ) : Prop :=
  ∃ z, On G S b z ∧ bd z = 0 ∧ ¬ ∃ c, On G S (b + 1) c ∧ bd c = z

omit [Fintype V] [DecidableEq V] in
theorem On.congr {G H : SimpleGraph V} {S : Finset V} {b : ℕ} {c : Finset V → ZMod 2}
    (h : ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → G.Adj x y) (hc : On G S b c) : On H S b c := fun τ hτ ↦ by
  obtain ⟨h1, h2, h3⟩ := hc τ hτ
  exact ⟨h1, h2, fun x hx y hy a ↦ h3 x hx y hy (h x (h2 hx) y (h2 hy) a)⟩

theorem Obs.congr {G H : SimpleGraph V} {S : Finset V} {b : ℕ}
    (h : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ H.Adj x y) (hc : Obs G S b) : Obs H S b := by
  obtain ⟨z, h1, h2, h3⟩ := hc
  exact ⟨z, h1.congr fun x hx y hy ↦ (h x hx y hy).2, h2, fun ⟨c, h4, h5⟩ ↦
    h3 ⟨c, h4.congr fun x hx y hy ↦ (h x hx y hy).1, h5⟩⟩

/-- A label without neighbours gives a cone. -/
theorem Obs.neighbour {G : SimpleGraph V} {S : Finset V} {b : ℕ} (h : Obs G S b) {v : V}
    (hv : v ∈ S) : ∃ w ∈ S, G.Adj v w := by
  by_contra! hn
  obtain ⟨z, h1, h2, h3⟩ := h
  refine h3 ⟨fun τ ↦ if v ∈ τ then z (τ.erase v) else 0, fun τ hτ ↦ ?_, ?_⟩
  · by_cases hvτ : v ∈ τ
    · simp only [hvτ, if_true] at hτ
      obtain ⟨a1, a2, a3⟩ := h1 _ hτ
      have hs : τ ⊆ S := fun x hx ↦ by
        by_cases e : x = v
        · exact e ▸ hv
        · exact a2 (mem_erase.2 ⟨e, hx⟩)
      refine ⟨?_, hs, fun x hx y hy a ↦ ?_⟩
      · rw [card_erase_of_mem hvτ] at a1
        have := card_pos.2 ⟨v, hvτ⟩
        omega
      · by_cases e : x = v
        · subst e; exact hn y (hs hy) a
        by_cases e' : y = v
        · subst e'; exact hn x (hs hx) a.symm
        exact a3 x (mem_erase.2 ⟨e, hx⟩) y (mem_erase.2 ⟨e', hy⟩) a
    · simp [hvτ] at hτ
  · funext τ
    by_cases hvτ : v ∈ τ
    · have h4 := congrFun h2 (τ.erase v)
      simp only [bd, Pi.zero_apply] at h4 ⊢
      rw [← add_sum_erase _ _ (mem_univ v)] at h4 ⊢
      rw [if_neg (notMem_erase v τ), insert_erase hvτ] at h4
      rw [if_pos hvτ, zero_add]
      have h5 := eq_neg_of_add_eq_zero_right h4
      rw [CharTwo.neg_eq] at h5
      rw [← h5]
      refine sum_congr rfl fun w hw ↦ ?_
      have hw' := ne_of_mem_erase hw
      by_cases hwτ : w ∈ τ
      · simp [hwτ, hw']
      · rw [if_neg hwτ, if_pos (mem_insert_of_mem hvτ), if_neg (by simp [hwτ]),
          erase_insert_of_ne hw']
    · simp only [bd]
      rw [sum_eq_single v]
      · simp [hvτ]
      · intro w _ hw
        by_cases hwτ : w ∈ τ <;> simp [hwτ, hvτ, Ne.symm hw]
      · simp

theorem Obs.empty {G : SimpleGraph V} {S : Finset V} (h : Obs G S 0) : S = ∅ := by
  by_contra hS
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 hS
  obtain ⟨z, h1, h2, h3⟩ := h
  refine h3 ⟨fun τ ↦ if τ = {v} then z ∅ else 0, fun τ hτ ↦ ?_, ?_⟩
  · have : τ = {v} := by by_contra e; simp [e] at hτ
    subst this
    exact ⟨by simp, by simpa using hv, by simp [Ind]⟩
  · funext τ
    by_cases e : τ = ∅
    · subst e
      simp [bd]
    · have : z τ = 0 := by
        by_contra hz
        exact e (card_eq_zero.1 (h1 τ hz).1)
      rw [this]
      refine sum_eq_zero fun w _ ↦ ?_
      by_cases a1 : w ∈ τ
      · simp [a1]
      by_cases a2 : insert w τ = {v}
      · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 e
        have e1 : x = v := by simpa [a2] using mem_insert_of_mem (b := w) hx
        have e2 : w = v := by simpa [a2] using mem_insert_self w τ
        exact absurd (by rw [e2, ← e1]; exact hx) a1
      · simp [a1, a2]

theorem Obs.nonempty {G : SimpleGraph V} {S : Finset V} {b : ℕ} (h : Obs G S (b + 1)) :
    S.Nonempty := by
  by_contra hS
  rw [not_nonempty_iff_eq_empty] at hS
  subst hS
  obtain ⟨z, h1, -, h3⟩ := h
  refine h3 ⟨0, fun τ hτ ↦ by simp at hτ, ?_⟩
  rw [bd_zero]
  funext τ
  by_contra hz
  obtain ⟨a1, a2, -⟩ := h1 τ (Ne.symm hz)
  rw [subset_empty.1 a2] at a1
  simp at a1

/-- One edge is deleted, or both ends and all their neighbours are removed. -/
theorem Obs.edge {G : SimpleGraph V} {S : Finset V} {b : ℕ} (h : Obs G S b) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) :
    Obs (G.deleteEdges {s(x, y)}) S b ∨ ∃ b', b = b' + 1 ∧
      ∀ S', (∀ v, v ∈ S' ↔ v ∈ S ∧ ¬ G.Adj x v ∧ ¬ G.Adj y v) → Obs G S' b' := by
  set H := G.deleteEdges {s(x, y)} with hH
  have adj {p q : V} : H.Adj p q ↔ G.Adj p q ∧ s(p, q) ≠ s(x, y) := by simp [hH]
  have back {τ : Finset V} (hτ : Ind H τ) (hn : ¬ (x ∈ τ ∧ y ∈ τ)) : Ind G τ := by
    intro p hp q hq a
    refine hτ p hp q hq (adj.2 ⟨a, fun e ↦ hn ?_⟩)
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hp, hq⟩
    · exact ⟨hq, hp⟩
  have hne : x ≠ y := hxy.ne
  obtain ⟨z, h1, h2, h3⟩ := h
  by_cases hc : ∃ c, On H S (b + 1) c ∧ bd c = z
  swap
  · exact .inl ⟨z, h1.congr fun p _ q _ a ↦ (adj.1 a).1, h2, hc⟩
  obtain ⟨c, c1, c2⟩ := hc
  right
  rcases b with _ | b
  · refine absurd ⟨c, fun τ hτ ↦ ?_, c2⟩ h3
    obtain ⟨a1, a2, a3⟩ := c1 τ hτ
    refine ⟨a1, a2, back a3 fun ⟨p, q⟩ ↦ hne (card_le_one.1 (by omega) x p y q)⟩
  refine ⟨b, rfl, fun S' hS' ↦ ?_⟩
  have xS' : x ∉ S' := fun hh ↦ ((hS' x).1 hh).2.2 hxy.symm
  have yS' : y ∉ S' := fun hh ↦ ((hS' y).1 hh).2.1 hxy
  let w : Finset V → ZMod 2 := fun σ ↦ if x ∈ σ ∨ y ∈ σ then 0 else c (insert x (insert y σ))
  refine ⟨w, fun σ hσ ↦ ?_, ?_, ?_⟩
  · have hn : ¬ (x ∈ σ ∨ y ∈ σ) := fun hh ↦ by simp [w, hh] at hσ
    simp only [w, hn, if_false] at hσ
    obtain ⟨a1, a2, a3⟩ := c1 _ hσ
    push Not at hn
    rw [card_insert_of_notMem (by simp [hne, hn.1]), card_insert_of_notMem hn.2] at a1
    refine ⟨by omega, fun p hp ↦ (hS' p).2 ⟨a2 (by simp [hp]), fun a ↦ ?_, fun a ↦ ?_⟩,
      back (a3.mono fun p hp ↦ by simp [hp]) fun hh ↦ hn.1 hh.1⟩
    · refine a3 x (by simp) p (by simp [hp]) (adj.2 ⟨a, fun e ↦ ?_⟩)
      rcases Sym2.eq_iff.1 e with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact hn.2 hp
      · exact hne rfl
    · refine a3 y (by simp) p (by simp [hp]) (adj.2 ⟨a, fun e ↦ ?_⟩)
      rcases Sym2.eq_iff.1 e with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact hne rfl
      · exact hn.1 hp
  · funext σ
    by_cases hn : x ∈ σ ∨ y ∈ σ
    · refine sum_eq_zero fun v _ ↦ ?_
      have : x ∈ insert v σ ∨ y ∈ insert v σ := by
        rcases hn with hn | hn <;> simp [hn]
      simp only [w, if_pos this]
      split_ifs <;> rfl
    · have h4 : z (insert x (insert y σ)) = 0 := by
        by_contra hz
        exact (h1 _ hz).2.2 x (by simp) y (by simp) hxy
      rw [← c2] at h4
      rw [Pi.zero_apply, ← h4]
      refine sum_congr rfl fun v _ ↦ ?_
      push Not at hn
      by_cases h5 : v ∈ σ
      · simp [h5]
      by_cases h6 : v = x
      · subst h6; simp [w]
      by_cases h7 : v = y
      · subst h7; simp [w]
      have h8 : ¬ (x ∈ insert v σ ∨ y ∈ insert v σ) := by
        simp [hn.1, hn.2, Ne.symm h6, Ne.symm h7]
      simp only [w, h5, h8, if_false]
      rw [if_neg (by simp [h5, h6, h7])]
      congr 1
      ext p
      simp only [mem_insert]
      tauto
  · rintro ⟨u, u1, u2⟩
    have ux {σ : Finset V} (hh : x ∈ σ ∨ y ∈ σ) : u σ = 0 := by
      by_contra hu
      rcases hh with hh | hh
      · exact xS' ((u1 σ hu).2.1 hh)
      · exact yS' ((u1 σ hu).2.1 hh)
    let U : Finset V → ZMod 2 := fun τ ↦ if x ∈ τ ∧ y ∈ τ then u ((τ.erase x).erase y) else 0
    have both {τ : Finset V} (hxτ : x ∈ τ) (hyτ : y ∈ τ) : bd U τ = c τ := by
      have e1 : w ((τ.erase x).erase y) = c τ := by
        simp only [w, mem_erase, ne_eq, not_true_eq_false, false_and, and_false, or_self, if_false]
        congr 1
        ext p
        simp only [mem_insert, mem_erase]
        by_cases p = x <;> by_cases p = y <;> simp_all
      rw [← e1, ← u2]
      refine sum_congr rfl fun v _ ↦ ?_
      by_cases h6 : v = x
      · subst h6
        rw [if_pos hxτ, if_neg (by simp), ux (.inl (mem_insert_self _ _))]
      by_cases h7 : v = y
      · subst h7
        rw [if_pos hyτ, if_neg (by simp), ux (.inr (mem_insert_self _ _))]
      by_cases h5 : v ∈ τ
      · simp [h5, h6, h7]
      · rw [if_neg h5, if_neg (by simp [h5])]
        simp only [U, mem_insert, hxτ, hyτ, or_true, and_self, if_true]
        rw [erase_insert_of_ne h6, erase_insert_of_ne h7]
    refine h3 ⟨c + bd U, fun τ hτ ↦ ?_, by rw [bd_add, bd_bd, add_zero, c2]⟩
    by_cases hn : x ∈ τ ∧ y ∈ τ
    · simp only [Pi.add_apply, both hn.1 hn.2, two_same, ne_eq, not_true_eq_false] at hτ
    by_cases hcτ : c τ ≠ 0
    · obtain ⟨a1, a2, a3⟩ := c1 τ hcτ
      exact ⟨a1, a2, back a3 hn⟩
    push Not at hcτ
    rw [Pi.add_apply, hcτ, zero_add] at hτ
    obtain ⟨v, hv, hU⟩ := bd_ne hτ
    have hb : x ∈ insert v τ ∧ y ∈ insert v τ := by
      by_contra hh
      simp only [U, if_neg hh, ne_eq, not_true_eq_false] at hU
    simp only [U, if_pos hb] at hU
    obtain ⟨a1, a2, a3⟩ := u1 _ hU
    rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, hb.2⟩), card_erase_of_mem hb.1,
      card_insert_of_notMem hv] at a1
    have key {p : V} (hp : p ∈ τ) (h1 : p ≠ x) (h2 : p ≠ y) :
        p ∈ S' ∧ p ∈ ((insert v τ).erase x).erase y := by
      have : p ∈ ((insert v τ).erase x).erase y := by simp [hp, h1, h2]
      exact ⟨a2 this, this⟩
    have hcard : 1 < #(insert v τ) := one_lt_card.2 ⟨x, hb.1, y, hb.2, hne⟩
    rw [card_insert_of_notMem hv] at hcard
    refine ⟨by omega, fun p hp ↦ ?_, fun p hp q hq a ↦ ?_⟩
    · by_cases h6 : p = x
      · exact h6 ▸ hx
      by_cases h7 : p = y
      · exact h7 ▸ hy
      exact ((hS' p).1 (key hp h6 h7).1).1
    · by_cases p1 : p = x
      · subst p1
        by_cases q2 : q = y
        · subst q2; exact hn ⟨hp, hq⟩
        · exact ((hS' q).1 (key hq a.ne.symm q2).1).2.1 a
      by_cases p2 : p = y
      · subst p2
        by_cases q1 : q = x
        · subst q1; exact hn ⟨hq, hp⟩
        · exact ((hS' q).1 (key hq q1 a.ne.symm).1).2.2 a
      by_cases q1 : q = x
      · subst q1; exact ((hS' p).1 (key hp p1 p2).1).2.1 a.symm
      by_cases q2 : q = y
      · subst q2; exact ((hS' p).1 (key hp p1 p2).1).2.2 a.symm
      exact a3 p (key hp p1 p2).2 q (key hq q1 q2).2 a

/-- **The pivot lemma.** The neighbours of `v` are listed in `l`. One of them lies in `S`, and the
obstruction survives with one label less after the removal of its neighbours, of itself and of all
later labels of the list. -/
theorem Obs.pivot {S : Finset V} {b : ℕ} {v : V} (hv : v ∈ S) (l : List V) :
    ∀ {G : SimpleGraph V}, Obs G S b → l.Nodup → (∀ w, G.Adj v w ↔ w ∈ l) →
      ∃ l₁ y l₂, l = l₁ ++ y :: l₂ ∧ y ∈ S ∧ ∃ b', b = b' + 1 ∧
        ∀ S', (∀ w, w ∈ S' ↔ w ∈ S ∧ ¬ G.Adj y w ∧ w ∉ y :: l₂) → Obs G S' b' := by
  induction l with
  | nil =>
    intro G h _ hl
    obtain ⟨w, -, hw⟩ := h.neighbour hv
    simp [hl] at hw
  | cons y l ih =>
    intro G h hd hl
    have hvy : G.Adj v y := (hl y).2 (by simp)
    have rest (h' : Obs (G.deleteEdges {s(v, y)}) S b) : ∃ l₁ y' l₂, y :: l = l₁ ++ y' :: l₂ ∧
        y' ∈ S ∧ ∃ b', b = b' + 1 ∧
        ∀ S', (∀ w, w ∈ S' ↔ w ∈ S ∧ ¬ G.Adj y' w ∧ w ∉ y' :: l₂) → Obs G S' b' := by
      have hyl : y ∉ l := (List.nodup_cons.1 hd).1
      have hl' (w : V) : (G.deleteEdges {s(v, y)}).Adj v w ↔ w ∈ l := by
        rw [SimpleGraph.deleteEdges_adj, hl, List.mem_cons, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd rfl h2
          · exact h1
        · intro h1
          refine ⟨.inr h1, fun e ↦ ?_⟩
          rcases Sym2.eq_iff.1 e with ⟨-, rfl⟩ | ⟨e1, -⟩
          · exact hyl h1
          · exact hvy.ne e1
      obtain ⟨l₁, y', l₂, e, hy', b', hb, hS⟩ := ih h' (List.nodup_cons.1 hd).2 hl'
      have hy'l : y' ∈ l := by simp [e]
      have hvy' : G.Adj v y' := (hl y').2 (by simp [hy'l])
      have hne : y' ≠ y := fun e ↦ hyl (e ▸ hy'l)
      refine ⟨y :: l₁, y', l₂, by simp [e], hy', b', hb, fun S' hS' ↦ ?_⟩
      have hvS' : v ∉ S' := fun hh ↦ ((hS' v).1 hh).2.1 hvy'.symm
      refine (hS S' fun w ↦ ?_).congr fun p hp q hq ↦ ?_
      · rw [hS', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        have : s(y', w) ≠ s(v, y) := fun e ↦ by
          rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨e1, -⟩
          · exact hvy'.ne e1.symm
          · exact hne e1
        simp [this]
      · rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, and_iff_left]
        intro e
        rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨-, e1⟩
        · exact hvS' (e1 ▸ hp)
        · exact hvS' (e1 ▸ hq)
    by_cases hy : y ∈ S
    · rcases h.edge hv hy hvy with h' | ⟨b', hb, h'⟩
      · exact rest h'
      · refine ⟨[], y, l, rfl, hy, b', hb, fun S' hS' ↦ h' S' fun w ↦ ?_⟩
        rw [hS', hl]
        tauto
    · refine rest (h.congr fun p hp q hq ↦ ?_)
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine (and_iff_left fun e ↦ ?_).symm
      rcases Sym2.eq_iff.1 e with ⟨-, e1⟩ | ⟨e1, -⟩
      · exact hy (e1 ▸ hq)
      · exact hy (e1 ▸ hp)

end Helpers

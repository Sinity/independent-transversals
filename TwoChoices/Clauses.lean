module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Clauses with two literals

A literal is a pair of a variable and a truth value, and a clause is an unordered pair of literals
with different variables. If every set `S` of variables contains at most `#S` clauses, there are two
different solutions. The proof removes one variable `r` at a time.

* If all clauses with `r` contain the same literal of `r`, make this literal true.
* Otherwise every literal occurs, and by counting it occurs exactly once. Let `u` and `v` be the
  partners of the two literals of `r`. If they have different variables, the clause `{u, v}`
  replaces the two clauses. If they have the same variable, no other clause contains it or `r`.
-/

@[expose] public section

namespace TwoChoices

open Finset Function

variable {V : Type*}

/-- One of the two literals of the clause is true. -/
def Satisfies (x : V → Bool) (c : Sym2 (V × Bool)) : Prop := ∃ l ∈ c, x l.1 = l.2

private theorem Satisfies.update [DecidableEq V] {x : V → Bool} {c : Sym2 (V × Bool)}
    (h : Satisfies x c) {r : V} (hr : ∀ l ∈ c, l.1 ≠ r) (b : Bool) :
    Satisfies (update x r b) c := by
  obtain ⟨l, hl, hx⟩ := h
  exact ⟨l, hl, by rw [update_of_ne (hr l hl), hx]⟩

open scoped Classical in
/-- If all literals occur and there are at most `#A` clauses, every literal occurs only once. -/
private theorem eq_of_mem_of_mem {C : Finset (Sym2 (V × Bool))} {A : Finset V} (hC : #C ≤ #A)
    (hlit : ∀ l : V × Bool, l.1 ∈ A → ∃ c ∈ C, l ∈ c) {l : V × Bool} (hl : l.1 ∈ A)
    {c c' : Sym2 (V × Bool)} (hc : c ∈ C) (hc' : c' ∈ C) (h : l ∈ c) (h' : l ∈ c') : c = c' := by
  have hsum : ∑ l ∈ A ×ˢ univ, #{c ∈ C | l ∈ c} = ∑ c ∈ C, #{l ∈ A ×ˢ univ | l ∈ c} :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun l c ↦ l ∈ c
  have htwo : ∀ c ∈ C, #{l ∈ A ×ˢ univ | l ∈ c} ≤ 2 := by
    intro c _
    induction c with
    | _ p q =>
      refine (card_le_card (t := {p, q}) fun l hl ↦ ?_).trans card_le_two
      simpa using (mem_filter.mp hl).2
  have hone : ∀ l ∈ A ×ˢ univ, 1 ≤ #{c ∈ C | l ∈ c} := by
    intro l hl
    obtain ⟨c, hc, h⟩ := hlit l (mem_product.mp hl).1
    exact card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, h⟩⟩
  have hle : ∑ l ∈ A ×ˢ univ, #{c ∈ C | l ∈ c} ≤ ∑ _l ∈ A ×ˢ (univ : Finset Bool), 1 := by
    have h1 := sum_le_card_nsmul C _ 2 htwo
    rw [smul_eq_mul] at h1
    rw [hsum, sum_const, card_product, card_univ, Fintype.card_bool, smul_eq_mul]
    lia
  have heq := (sum_eq_sum_iff_of_le hone).mp (le_antisymm (sum_le_sum hone) hle) l
    (mem_product.mpr ⟨hl, mem_univ _⟩)
  exact card_le_one.mp heq.ge c (mem_filter.mpr ⟨hc, h⟩) c' (mem_filter.mpr ⟨hc', h'⟩)

open scoped Classical in
/-- **Two solutions.** The clauses have variables in `A`. -/
theorem exists_two_solutions (A : Finset V) (C : Finset (Sym2 (V × Bool)))
    (h2 : ∀ c ∈ C, ¬ (c.map Prod.fst).IsDiag) (hA : ∀ c ∈ C, ∀ l ∈ c, l.1 ∈ A)
    (hC : ∀ S ⊆ A, #{c ∈ C | ∀ l ∈ c, l.1 ∈ S} ≤ #S) :
    ∃ x y : V → Bool, (∀ c ∈ C, Satisfies x c) ∧ (∀ c ∈ C, Satisfies y c) ∧
      (A.Nonempty → ∃ v ∈ A, x v ≠ y v) := by
  induction A using Finset.strongInduction generalizing C with
  | H A ih =>
  by_cases hpure : ∃ r ∈ A, ∃ b, ∀ c ∈ C, ∀ b', (r, b') ∈ c → (r, b) ∈ c
  · -- The literal `(r, b)` can be made true.
    obtain ⟨r, hr, b, hb⟩ := hpure
    have hne : ∀ c ∈ C, (r, b) ∉ c → ∀ l ∈ c, l.1 ≠ r := by
      rintro c hc h ⟨s, b'⟩ hl rfl
      exact h (hb c hc b' hl)
    obtain ⟨x, y, hx, hy, hxy⟩ := ih (A.erase r) (erase_ssubset hr) {c ∈ C | (r, b) ∉ c}
      (fun c hc ↦ h2 c (mem_filter.mp hc).1)
      (fun c hc l hl ↦ mem_erase.mpr ⟨hne c (mem_filter.mp hc).1 (mem_filter.mp hc).2 l hl,
        hA c (mem_filter.mp hc).1 l hl⟩)
      (fun S hS ↦ (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (hC S (hS.trans (erase_subset _ _))))
    have key : ∀ z : V → Bool, (∀ c ∈ ({c ∈ C | (r, b) ∉ c} : Finset _), Satisfies z c) →
        ∀ c ∈ C, Satisfies (update z r b) c := by
      intro z hz c hc
      by_cases h : (r, b) ∈ c
      · exact ⟨(r, b), h, update_self _ _ _⟩
      · exact (hz c (mem_filter.mpr ⟨hc, h⟩)).update (hne c hc h) b
    by_cases hnonempty : (A.erase r).Nonempty
    · obtain ⟨v, hv, h⟩ := hxy hnonempty
      refine ⟨_, _, key x hx, key y hy, fun _ ↦ ⟨v, mem_of_mem_erase hv, ?_⟩⟩
      rwa [update_of_ne (ne_of_mem_erase hv), update_of_ne (ne_of_mem_erase hv)]
    · -- There is only one variable, so there are no clauses.
      have hall : ∀ v ∈ A, v = r := fun v hv ↦ by
        by_contra h
        exact hnonempty ⟨v, mem_erase.mpr ⟨h, hv⟩⟩
      have hempty : ∀ c ∈ C, False := by
        intro c hc
        induction c with
        | _ p q =>
          refine h2 _ hc ?_
          rw [Sym2.map_mk, Sym2.mk_isDiag_iff, hall _ (hA _ hc p (Sym2.mem_mk_left p q)),
            hall _ (hA _ hc q (Sym2.mem_mk_right p q))]
      exact ⟨fun _ ↦ true, fun _ ↦ false, fun c hc ↦ (hempty c hc).elim,
        fun c hc ↦ (hempty c hc).elim, fun _ ↦ ⟨r, hr, by simp⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · have hempty : ∀ c ∈ C, False := by
      intro c hc
      induction c with
      | _ p q => exact notMem_empty _ (hA _ hc p (Sym2.mem_mk_left p q))
    exact ⟨fun _ ↦ true, fun _ ↦ true, fun c hc ↦ (hempty c hc).elim,
      fun c hc ↦ (hempty c hc).elim, fun h ↦ (not_nonempty_empty h).elim⟩
  -- Every literal occurs exactly once.
  have hlit : ∀ l : V × Bool, l.1 ∈ A → ∃ c ∈ C, l ∈ c := by
    rintro ⟨s, b⟩ hs
    by_contra h
    push Not at h
    refine hpure ⟨s, hs, !b, fun c hc b' hb' ↦ ?_⟩
    rcases Bool.eq_or_eq_not b' b with rfl | rfl
    · exact (h c hc hb').elim
    · exact hb'
  have hcard : #C ≤ #A := by
    have h := hC A Subset.rfl
    rwa [filter_true_of_mem hA] at h
  have huniq : ∀ {l : V × Bool}, l.1 ∈ A → ∀ {c c'}, c ∈ C → c' ∈ C → l ∈ c → l ∈ c' → c = c' :=
    fun hl _ _ ↦ eq_of_mem_of_mem hcard hlit hl
  obtain ⟨c₁, h₁, hr₁⟩ := hlit (r, true) hr
  obtain ⟨c₂, h₂, hr₂⟩ := hlit (r, false) hr
  obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hr₁
  obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hr₂
  have hu : r ≠ u.1 := by simpa using h2 _ h₁
  have hv : r ≠ v.1 := by simpa using h2 _ h₂
  have huA : u.1 ∈ A := hA _ h₁ u (Sym2.mem_mk_right _ _)
  have hvA : v.1 ∈ A := hA _ h₂ v (Sym2.mem_mk_right _ _)
  have h12 : s((r, true), u) ≠ s((r, false), v) := by
    intro h
    have h' : (r, true) ∈ s((r, false), v) := h ▸ hr₁
    rcases Sym2.mem_iff.mp h' with h' | h'
    · simp at h'
    · exact hv (congrArg Prod.fst h')
  -- The other clauses.
  obtain ⟨D, hD⟩ : ∃ D, D = {c ∈ C | c ≠ s((r, true), u) ∧ c ≠ s((r, false), v)} := ⟨_, rfl⟩
  have memD : ∀ {c}, c ∈ D ↔ c ∈ C ∧ c ≠ s((r, true), u) ∧ c ≠ s((r, false), v) := by simp [hD]
  have hDr : ∀ c ∈ D, ∀ l ∈ c, l.1 ≠ r := by
    rintro c hc ⟨s, b⟩ hl rfl
    obtain ⟨hc, hc₁, hc₂⟩ := memD.mp hc
    cases b
    · exact hc₂ (huniq hr hc h₂ hl hr₂)
    · exact hc₁ (huniq hr hc h₁ hl hr₁)
  have hsplit : ∀ {x : V → Bool}, Satisfies x s((r, true), u) → Satisfies x s((r, false), v) →
      (∀ c ∈ D, Satisfies x c) → ∀ c ∈ C, Satisfies x c := by
    intro x hx₁ hx₂ hx c hc
    by_cases hc₁ : c = s((r, true), u)
    · rwa [hc₁]
    by_cases hc₂ : c = s((r, false), v)
    · rwa [hc₂]
    exact hx c (memD.mpr ⟨hc, hc₁, hc₂⟩)
  by_cases huv : u.1 = v.1
  · -- The variables `r` and `u.1` occur in no other clause.
    have hne : u.2 ≠ v.2 := by
      intro h
      obtain rfl : u = v := Prod.ext huv h
      exact h12 (huniq huA h₁ h₂ (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _))
    have hDu : ∀ c ∈ D, ∀ l ∈ c, l.1 ≠ u.1 := by
      intro c hc l hl hlu
      obtain ⟨hc, hc₁, hc₂⟩ := memD.mp hc
      by_cases h : l.2 = u.2
      · obtain rfl : l = u := Prod.ext hlu h
        exact hc₁ (huniq huA hc h₁ hl (Sym2.mem_mk_right _ _))
      · have h' : l.2 = v.2 := by
          revert h hne
          cases l.2 <;> cases u.2 <;> cases v.2 <;> simp
        obtain rfl : l = v := Prod.ext (hlu.trans huv) h'
        exact hc₂ (huniq hvA hc h₂ hl (Sym2.mem_mk_right _ _))
    obtain ⟨x, -, hx, -, -⟩ := ih ((A.erase r).erase u.1)
      ((erase_subset _ _).trans_ssubset (erase_ssubset hr)) D (fun c hc ↦ h2 c (memD.mp hc).1)
      (fun c hc l hl ↦ mem_erase.mpr ⟨hDu c hc l hl, mem_erase.mpr ⟨hDr c hc l hl,
        hA c (memD.mp hc).1 l hl⟩⟩)
      (fun S hS ↦ (card_le_card (filter_subset_filter _ fun c hc ↦ (memD.mp hc).1)).trans
        (hC S (hS.trans ((erase_subset _ _).trans (erase_subset _ _)))))
    have hrest : ∀ b b', ∀ c ∈ D, Satisfies (update (update x r b) u.1 b') c := fun b b' c hc ↦
      ((hx c hc).update (hDr c hc) b).update (hDu c hc) b'
    refine ⟨update (update x r true) u.1 v.2, update (update x r false) u.1 u.2,
      hsplit ⟨_, Sym2.mem_mk_left _ _, ?_⟩ ⟨v, Sym2.mem_mk_right _ _, ?_⟩ (hrest _ _),
      hsplit ⟨u, Sym2.mem_mk_right _ _, update_self _ _ _⟩ ⟨_, Sym2.mem_mk_left _ _, ?_⟩
        (hrest _ _), fun _ ↦ ⟨r, hr, ?_⟩⟩
    · rw [update_of_ne hu, update_self]
    · rw [← huv, update_self]
    · rw [update_of_ne hu, update_self]
    · rw [update_of_ne hu, update_of_ne hu, update_self, update_self]
      simp
  · -- The clause `{u, v}` replaces the two clauses with `r`.
    obtain ⟨x, y, hx, hy, hxy⟩ := ih (A.erase r) (erase_ssubset hr) (insert s(u, v) D)
      (fun c hc ↦ by
        rcases mem_insert.mp hc with rfl | hc
        · simpa using huv
        · exact h2 c (memD.mp hc).1)
      (fun c hc l hl ↦ by
        rcases mem_insert.mp hc with rfl | hc
        · rcases Sym2.mem_iff.mp hl with rfl | rfl
          exacts [mem_erase.mpr ⟨hu.symm, huA⟩, mem_erase.mpr ⟨hv.symm, hvA⟩]
        · exact mem_erase.mpr ⟨hDr c hc l hl, hA c (memD.mp hc).1 l hl⟩)
      (fun S hS ↦ by
        have hrS : r ∉ S := fun h ↦ notMem_erase r A (hS h)
        by_cases h : u.1 ∈ S ∧ v.1 ∈ S
        · have hle := hC (insert r S) (insert_subset hr (hS.trans (erase_subset _ _)))
          rw [card_insert_of_notMem hrS] at hle
          have hsub : insert s((r, true), u) (insert s((r, false), v)
              ({c ∈ D | ∀ l ∈ c, l.1 ∈ S} : Finset _)) ⊆ {c ∈ C | ∀ l ∈ c, l.1 ∈ insert r S} := by
            intro c hc
            rw [mem_filter]
            rcases mem_insert.mp hc with rfl | hc
            · refine ⟨h₁, fun l hl ↦ ?_⟩
              rcases Sym2.mem_iff.mp hl with rfl | rfl
              exacts [mem_insert_self _ _, mem_insert_of_mem h.1]
            rcases mem_insert.mp hc with rfl | hc
            · refine ⟨h₂, fun l hl ↦ ?_⟩
              rcases Sym2.mem_iff.mp hl with rfl | rfl
              exacts [mem_insert_self _ _, mem_insert_of_mem h.2]
            · obtain ⟨hc, hl⟩ := mem_filter.mp hc
              exact ⟨(memD.mp hc).1, fun l h ↦ mem_insert_of_mem (hl l h)⟩
          have hn₂ : s((r, false), v) ∉ ({c ∈ D | ∀ l ∈ c, l.1 ∈ S} : Finset _) := fun h ↦
            (memD.mp (mem_filter.mp h).1).2.2 rfl
          have hn₁ : s((r, true), u) ∉ insert s((r, false), v)
              ({c ∈ D | ∀ l ∈ c, l.1 ∈ S} : Finset _) := by
            intro h
            rcases mem_insert.mp h with h | h
            exacts [h12 h, (memD.mp (mem_filter.mp h).1).2.1 rfl]
          have h3 := card_le_card hsub
          rw [card_insert_of_notMem hn₁, card_insert_of_notMem hn₂] at h3
          have h4 := card_insert_le s(u, v) ({c ∈ D | ∀ l ∈ c, l.1 ∈ S} : Finset _)
          rw [filter_insert]
          split_ifs <;> lia
        · refine (card_le_card fun c hc ↦ ?_).trans (hC S (hS.trans (erase_subset _ _)))
          obtain ⟨hc, hl⟩ := mem_filter.mp hc
          rcases mem_insert.mp hc with rfl | hc
          · exact (h ⟨hl u (Sym2.mem_mk_left _ _), hl v (Sym2.mem_mk_right _ _)⟩).elim
          · exact mem_filter.mpr ⟨(memD.mp hc).1, hl⟩)
    have key : ∀ z : V → Bool, (∀ c ∈ insert s(u, v) D, Satisfies z c) →
        ∀ c ∈ C, Satisfies (update z r (!(z u.1 == u.2))) c := by
      intro z hz
      have hrest : ∀ b, ∀ c ∈ D, Satisfies (update z r b) c := fun b c hc ↦
        (hz c (mem_insert_of_mem hc)).update (hDr c hc) b
      by_cases h : z u.1 = u.2
      · refine hsplit ⟨u, Sym2.mem_mk_right _ _, ?_⟩ ⟨_, Sym2.mem_mk_left _ _, ?_⟩ (hrest _)
        · rw [update_of_ne hu.symm, h]
        · rw [update_self]; simp [h]
      · refine hsplit ⟨_, Sym2.mem_mk_left _ _, ?_⟩ ⟨v, Sym2.mem_mk_right _ _, ?_⟩ (hrest _)
        · rw [update_self]; simp [h]
        · rw [update_of_ne hv.symm]
          obtain ⟨l, hl, hzl⟩ := hz _ (mem_insert_self _ _)
          rcases Sym2.mem_iff.mp hl with rfl | rfl
          exacts [(h hzl).elim, hzl]
    obtain ⟨w, hw, h⟩ := hxy ⟨u.1, mem_erase.mpr ⟨hu.symm, huA⟩⟩
    refine ⟨_, _, key x hx, key y hy, fun _ ↦ ⟨w, mem_of_mem_erase hw, ?_⟩⟩
    rwa [update_of_ne (ne_of_mem_erase hw), update_of_ne (ne_of_mem_erase hw)]

end TwoChoices

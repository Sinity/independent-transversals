module

public import FreeLabel.Choices
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Haxell's theorem with masses

If the rows have mass `2` and the labels in conflict with one label have mass at most `1`, there is
a choice of one label of positive mass from every row without conflicts. So the count is positive,
also without free labels.

`Trans`, `Trans.insert` and `dominated` are taken from `DegreeTwo.Positive` in the main project. The
proof merges classes. Suppose the classes `I` have no transversal but `I \ {a}` has one, `t`. Take a
live vertex `v` of class `a`; it conflicts with some `m = t b`. If the conflict `vm` can be deleted
without creating a transversal, delete it. Otherwise there is a transversal whose only conflict is
`vm`. Remove the neighbours of `v` and `m`, merge class `b` into `a`, and repeat. This ends with a
set `S` of classes dominated by `2(|S|-1)` vertices.
-/

public section

namespace FreeLabel

open Finset
open scoped Classical

section Classes

variable {V ι : Type*}

/-- `t` picks a live vertex from each class in `I`, without conflicts. -/
def Trans (E : V → V → Prop) (U : V → Prop) (c : V → ι) (I : Finset ι) (t : ι → V) : Prop :=
  (∀ i ∈ I, U (t i) ∧ c (t i) = i) ∧ ∀ i ∈ I, ∀ j ∈ I, ¬ E (t i) (t j)

/-- Adding a vertex of a new class that has no conflict with the others. -/
theorem Trans.insert {E : V → V → Prop} {U : V → Prop} {c : V → ι} {I : Finset ι} {t : ι → V}
    (symm : ∀ x y, E x y → E y x) (irr : ∀ x, ¬ E x x) (ht : Trans E U c I t) {a : ι} (ha : a ∉ I)
    {v : V} (hU : U v) (hc : c v = a) (hv : ∀ i ∈ I, ¬ E v (t i)) :
    Trans E U c (insert a I) (Function.update t a v) := by
  have e : ∀ i ∈ I, Function.update t a v i = t i := fun i hi =>
    Function.update_of_ne (fun h => ha (by rw [← h]; exact hi)) _ _
  refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
  · rcases mem_insert.1 hi with rfl | hi
    · simpa using ⟨hU, hc⟩
    · rw [e i hi]; exact ht.1 i hi
  · rcases mem_insert.1 hi with hi' | hi' <;> rcases mem_insert.1 hj with hj' | hj'
    · rw [hi', hj']; simpa using irr v
    · rw [hi', e j hj']; simpa using hv j hj'
    · rw [hj', e i hi']; simpa using fun h => hv i hi' (symm _ _ h)
    · rw [e i hi', e j hj']; exact ht.2 i hi' j hj'

/-- If `I` has no transversal but `I \ {a}` has one, some set of classes containing `a` is dominated
by few vertices. -/
theorem dominated [Fintype V] (k : ℕ) : ∀ (E : V → V → Prop) (U : V → Prop) (c : V → ι)
    (I : Finset ι) (a : ι)
    (t : ι → V), I.card + {p : V × V | E p.1 p.2}.ncard ≤ k →
    (∀ x y, E x y → E y x) → (∀ x, ¬ E x x) → a ∈ I → (∀ s, ¬ Trans E U c I s) →
    Trans E U c (I.erase a) t →
    ∃ (S : Finset ι) (D : Finset V), a ∈ S ∧ S ⊆ I ∧ D.card + 2 ≤ 2 * S.card ∧
      ∀ x, U x → c x ∈ S → ∃ y ∈ D, E y x := by
  induction k with
  | zero =>
    intro E U c I a t hk _ _ ha
    have := card_pos.2 ⟨a, ha⟩
    omega
  | succ k ih =>
    intro E U c I a t hk symm irr ha no ht
    by_cases hv : ∃ v, U v ∧ c v = a
    swap
    · exact ⟨{a}, ∅, by simp, by simpa using ha, by simp, fun x hx hc =>
        absurd ⟨x, hx, by simpa using hc⟩ hv⟩
    obtain ⟨v, hvU, hva⟩ := hv
    -- the conflict between `v` and `m = t b`
    obtain ⟨b, hb, hvm⟩ : ∃ b ∈ I.erase a, E v (t b) := by
      by_contra h
      push Not at h
      have := ht.insert symm irr (notMem_erase a I) hvU hva h
      rw [insert_erase ha] at this
      exact no _ this
    obtain ⟨hba, hbI⟩ := mem_erase.1 hb
    obtain ⟨hmU, hmb⟩ := ht.1 b hb
    generalize t b = m at hvm hmU hmb
    -- delete that conflict
    let E' : V → V → Prop := fun x y => E x y ∧ ¬ (x = v ∧ y = m) ∧ ¬ (x = m ∧ y = v)
    by_cases h' : ∀ s, ¬ Trans E' U c I s
    · have lt : {p : V × V | E' p.1 p.2}.ncard < {p : V × V | E p.1 p.2}.ncard := by
        refine Set.ncard_lt_ncard ⟨fun p hp => hp.1, fun h => ?_⟩ (Set.toFinite _)
        exact (h (show (v, m) ∈ {p : V × V | E p.1 p.2} from hvm)).2.1 ⟨rfl, rfl⟩
      obtain ⟨S, D, h1, h2, h3, h4⟩ := ih E' U c I a t (by omega)
        (fun x y h => ⟨symm _ _ h.1, fun e => h.2.2 ⟨e.2, e.1⟩, fun e => h.2.1 ⟨e.2, e.1⟩⟩)
        (fun x h => irr x h.1) ha h' ⟨ht.1, fun i hi j hj h => ht.2 i hi j hj h.1⟩
      exact ⟨S, D, h1, h2, h3, fun x hx hc => (h4 x hx hc).imp fun y hy => ⟨hy.1, hy.2.1⟩⟩
    -- a transversal `s` whose only conflict is `v m`
    push Not at h'
    obtain ⟨s, hs⟩ := h'
    have key : s a = v ∧ s b = m := by
      by_contra hne
      refine no s ⟨hs.1, fun i hi j hj h => hs.2 i hi j hj ⟨h, ?_, ?_⟩⟩
      · rintro ⟨e1, e2⟩
        have hi' := (hs.1 i hi).2; have hj' := (hs.1 j hj).2
        rw [e1, hva] at hi'; rw [e2, hmb] at hj'
        subst hi' hj'; exact hne ⟨e1, e2⟩
      · rintro ⟨e1, e2⟩
        have hi' := (hs.1 i hi).2; have hj' := (hs.1 j hj).2
        rw [e1, hmb] at hi'; rw [e2, hva] at hj'
        subst hi' hj'; exact hne ⟨e2, e1⟩
    obtain ⟨sa, sb⟩ := key
    -- merge `b` into `a` and drop the neighbours of `v` and `m`
    let U' : V → Prop := fun x => U x ∧ ¬ E v x ∧ ¬ E m x
    let c' : V → ι := fun x => if c x = b then a else c x
    have cne : ∀ x i, c' x = i → i ≠ a → c x = i := by
      intro x i h hi
      by_cases hx : c x = b
      · simp only [c', hx, ite_true] at h; exact absurd h.symm hi
      · simpa [c', hx] using h
    have cardI := card_erase_add_one hbI
    obtain ⟨S, D, h1, h2, h3, h4⟩ := ih E U' c' (I.erase b) a s (by omega) symm irr
      (mem_erase.2 ⟨hba.symm, ha⟩) (by
        intro r hr
        have haJ : a ∈ I.erase b := mem_erase.2 ⟨hba.symm, ha⟩
        -- the classes other than `a` and `b`
        have rest : Trans E U c ((I.erase b).erase a) r :=
          ⟨fun i hi => ⟨(hr.1 i (mem_of_mem_erase hi)).1.1,
            cne _ _ (hr.1 i (mem_of_mem_erase hi)).2 (ne_of_mem_erase hi)⟩,
            fun i hi j hj => hr.2 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)⟩
        obtain ⟨⟨hU, nv, nm⟩, hc⟩ := hr.1 a haJ
        by_cases hx : c (r a) = b
        · -- `r a` lies in class `b`: put `v` in class `a`
          have q1 := rest.insert symm irr (notMem_erase a _) hvU hva
            fun i hi => (hr.1 i (mem_of_mem_erase hi)).1.2.1
          rw [insert_erase haJ] at q1
          have q2 := q1.insert symm irr (notMem_erase b I) hU hx (by
            intro i hi
            by_cases hia : i = a
            · subst hia; simpa using fun h => nv (symm _ _ h)
            · rw [Function.update_of_ne hia]; exact hr.2 a haJ i hi)
          rw [insert_erase hbI] at q2
          exact no _ q2
        · -- `r a` lies in class `a`: put `m` in class `b`
          have q1 : Trans E U c (I.erase b) r := by
            refine ⟨fun i hi => ⟨(hr.1 i hi).1.1, ?_⟩, hr.2⟩
            have := (hr.1 i hi).2
            by_cases hia : i = a
            · subst hia; simpa [c', hx] using this
            · exact cne _ _ this hia
          have q2 := q1.insert symm irr (notMem_erase b I) hmU hmb fun i hi => (hr.1 i hi).1.2.2
          rw [insert_erase hbI] at q2
          exact no _ q2)
      (by
        have e' : ∀ i ∈ (I.erase b).erase a, i ∈ I ∧ i ≠ a ∧ i ≠ b := fun i hi =>
          ⟨mem_of_mem_erase (mem_of_mem_erase hi), ne_of_mem_erase hi,
            ne_of_mem_erase (mem_of_mem_erase hi)⟩
        have nv : ∀ i ∈ I, i ≠ a → s i ≠ v := fun i hi h e => h (by
          rw [← (hs.1 i hi).2, e, hva])
        have nm : ∀ i ∈ I, i ≠ b → s i ≠ m := fun i hi h e => h (by
          rw [← (hs.1 i hi).2, e, hmb])
        refine ⟨fun i hi => ?_, fun i hi j hj h => ?_⟩
        · obtain ⟨hi, ia, ib⟩ := e' i hi
          refine ⟨⟨(hs.1 i hi).1, fun h => ?_, fun h => ?_⟩, ?_⟩
          · exact hs.2 a ha i hi ⟨sa ▸ h, fun e => nm i hi ib e.2, fun e => nv i hi ia e.2⟩
          · exact hs.2 b hbI i hi ⟨sb ▸ h, fun e => nm i hi ib e.2, fun e => nv i hi ia e.2⟩
          · simp only [c', (hs.1 i hi).2, ib, ite_false]
        · obtain ⟨hi, ia, ib⟩ := e' i hi
          obtain ⟨hj, ja, jb⟩ := e' j hj
          exact hs.2 i hi j hj ⟨h, fun e => nv i hi ia e.1, fun e => nm i hi ib e.1⟩)
    have hbS : b ∉ S := fun h => notMem_erase b I (h2 h)
    refine ⟨insert b S, insert v (insert m D), mem_insert_of_mem h1,
      insert_subset hbI (h2.trans (erase_subset _ _)), ?_, fun x hx hc => ?_⟩
    · have := card_insert_le v (insert m D)
      have := card_insert_le m D
      rw [card_insert_of_notMem hbS]
      omega
    · by_cases xv : E v x
      · exact ⟨v, by simp, xv⟩
      by_cases xm : E m x
      · exact ⟨m, by simp, xm⟩
      have : c' x ∈ S := by
        by_cases hxb : c x = b
        · simpa [c', hxb] using h1
        · simpa [c', hxb] using (mem_insert.1 hc).resolve_left hxb
      obtain ⟨y, hy, hyx⟩ := h4 x ⟨hx, xv, xm⟩ this
      exact ⟨y, by simp [hy], hyx⟩

end Classes

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z : R → ℝ}

/-- **Haxell's theorem with masses.** -/
theorem exists_transversal (hm : ∀ v, 0 ≤ m v) (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) :
    ∃ t : ∀ r, L r, (∀ r, 0 < m ⟨r, t r⟩) ∧ ∀ r s, r ≠ s → ¬ G.Adj ⟨r, t r⟩ ⟨s, t s⟩ := by
  set E : (Σ r, L r) → (Σ r, L r) → Prop := fun x y ↦ y.1 ≠ x.1 ∧ G.Adj x y with hE
  have symm : ∀ x y, E x y → E y x := fun x y h ↦ ⟨h.1.symm, h.2.symm⟩
  have live : ∀ r, ∃ a, 0 < m ⟨r, a⟩ := fun r ↦ by
    by_contra! h
    have := sum_nonpos (s := univ) fun a _ ↦ h a
    linarith [mass r]
  have main : ∀ I : Finset R, ∃ t, Trans E (fun v ↦ 0 < m v) Sigma.fst I t := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact ⟨fun r ↦ ⟨r, (live r).choose⟩, by simp [Trans]⟩
    | insert a I ha ih =>
      obtain ⟨t, ht⟩ := ih
      by_contra! no
      obtain ⟨S, D, -, -, h3, h4⟩ := dominated _ E (fun v ↦ 0 < m v) Sigma.fst (insert a I) a t
        le_rfl symm (fun x h ↦ h.1 rfl) (mem_insert_self a I) no (by rwa [erase_insert ha])
      have h5 : ∀ v : Σ r, L r, v.1 ∈ S → m v ≤ ∑ y ∈ D, conflict G y v * m v := by
        intro v hv
        have h0 : ∀ y ∈ D, 0 ≤ conflict G y v * m v := fun y _ ↦
          mul_nonneg (conflict_nonneg _ _) (hm v)
        rcases (hm v).eq_or_lt with h | h
        · exact h.symm.trans_le (sum_nonneg h0)
        · obtain ⟨y, hy, hyv⟩ := h4 v h hv
          refine le_trans (le_of_eq ?_) (single_le_sum h0 hy)
          rw [conflict, ite_eq_left hyv, one_mul]
      have lower : (2 * #S : ℝ) = ∑ v : Σ r, L r, if v.1 ∈ S then m v else 0 := by
        rw [Fintype.sum_sigma, ← sum_filter_add_sum_filter_not univ (· ∈ S)]
        rw [sum_congr rfl fun r hr ↦ show ∑ a, (if r ∈ S then m ⟨r, a⟩ else 0) = 2 by
            simp only [(mem_filter.mp hr).2, ite_true, mass],
          sum_eq_zero (s := {r | r ∉ S}) fun r hr ↦ by simp [(mem_filter.mp hr).2]]
        simp [mul_comm]
      have upper : (∑ v : Σ r, L r, if v.1 ∈ S then m v else 0) ≤ #D := by
        calc _ ≤ ∑ v, ∑ y ∈ D, conflict G y v * m v := sum_le_sum fun v _ ↦ by
              split_ifs with hv
              exacts [h5 v hv, sum_nonneg fun y _ ↦ mul_nonneg (conflict_nonneg _ _) (hm v)]
          _ = ∑ y ∈ D, ∑ v, conflict G y v * m v := sum_comm
          _ ≤ ∑ _y ∈ D, 1 := sum_le_sum fun y _ ↦ load y
          _ = #D := by simp
      have h6 : (#D + 2 : ℝ) ≤ 2 * #S := by exact_mod_cast h3
      linarith
  obtain ⟨t, ht⟩ := main univ
  have h1 : ∀ r, ∃ a : L r, t r = ⟨r, a⟩ := fun r ↦ by
    obtain ⟨-, h⟩ := ht.1 r (mem_univ r)
    generalize t r = v at h
    subst h
    exact ⟨v.2, rfl⟩
  choose s hs using h1
  refine ⟨s, fun r ↦ hs r ▸ (ht.1 r (mem_univ r)).1, fun r r' hr hadj ↦ ?_⟩
  have h2 := ht.2 r (mem_univ r) r' (mem_univ r')
  rw [hs r, hs r'] at h2
  exact h2 ⟨hr.symm, hadj⟩

/-- The count is positive, also if some or all free labels have mass `0`. -/
theorem count_pos_of_nonneg (hm : ∀ v, 0 ≤ m v) (mass : ∀ r, ∑ a, m ⟨r, a⟩ = 2)
    (load : ∀ v, ∑ u, conflict G v u * m u ≤ 1) (hz : ∀ r, 0 ≤ z r) (A : Finset R) :
    0 < count G m z A := by
  obtain ⟨t, h1, h2⟩ := exists_transversal hm mass load
  set x : ∀ r, Option (L r) := fun r ↦ if r ∈ A then some (t r) else none with hx
  have hc : Compatible G x := by
    intro r s hrs a ha b hb
    simp only [hx, Option.mem_def] at ha hb
    split_ifs at ha hb
    obtain rfl := Option.some_inj.mp ha
    obtain rfl := Option.some_inj.mp hb
    exact h2 r s hrs
  have h3 : 0 < ∏ r, factor m z A r (x r) := prod_pos fun r _ ↦ by
    by_cases hr : r ∈ A <;> simp [hx, factor, hr, h1]
  rw [count, total]
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun x ↦
    (if Compatible G x then ∏ r, factor m z A r (x r) else 0) * 1) (fun y _ ↦ ?_) (mem_univ x))
  · simpa only [ite_eq_left hc, mul_one] using h3
  · split_ifs
    exacts [by simpa using prod_factor_nonneg hm hz y, by simp]

end FreeLabel

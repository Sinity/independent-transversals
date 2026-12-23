module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.PiLex
public import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# Searching for an independent transversal among marked labels

`V` is the set of labels, `row v` the row of the label `v`, and `adj` the conflicts, which only join
labels of different rows. Given a partial transversal `T₀` and a set `P` of marked labels,
`exists_stuck` finds a partial transversal `T`, with labels from `P` or `T₀`, and a list of centers
at which the search is stuck: every marked label in the rows reached so far conflicts with a chosen
label of these rows or with a center. Instead of following an algorithm we take a state that is
extremal: fewest open rows, then lexicographically smallest numbers of blockers.
-/

@[expose] public section

namespace ShortRows

open Finset
open scoped Classical

variable {R V : Type*} {row : V → R} {adj : V → V → Prop}

/-- A set of labels from different rows without conflicts. -/
def Partial (row : V → R) (adj : V → V → Prop) (T : Finset V) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, ¬ adj u v ∧ (row u = row v → u = v)

/-- The rows of `D` in which `T` has no marked label. -/
noncomputable def openRows (row : V → R) (D : Finset R) (P T : Finset V) : Finset R :=
  D.filter fun r ↦ ∀ t ∈ T, row t = r → t ∉ P

/-- The chosen labels in conflict with one of the centers `l`. -/
noncomputable def blockers (adj : V → V → Prop) (T : Finset V) (l : List V) : Finset V :=
  T.filter fun t ↦ ∃ a ∈ l, adj a t

/-- The rows reached by the centers `l`: the open rows and the rows of the blockers. -/
noncomputable def reached (row : V → R) (adj : V → V → Prop) (O : Finset R) (T : Finset V)
    (l : List V) : Finset R :=
  O ∪ (blockers adj T l).image row

/-- `y` is in a reached row and in conflict with no label chosen there and with no center. -/
def Fits (row : V → R) (adj : V → V → Prop) (O : Finset R) (T : Finset V) (l : List V)
    (y : V) : Prop :=
  row y ∈ reached row adj O T l ∧ (∀ t ∈ T, row t ∈ reached row adj O T l → ¬ adj y t) ∧
    ∀ a ∈ l, ¬ adj y a

/-- Every center is marked and fitted when it was added. -/
def Centers (row : V → R) (adj : V → V → Prop) (P : Finset V) (O : Finset R) (T : Finset V)
    (l : List V) : Prop :=
  ∀ i (h : i < l.length), l[i] ∈ P ∧ Fits row adj O T (l.take i) l[i]

theorem mem_openRows {D : Finset R} {P T : Finset V} {r : R} :
    r ∈ openRows row D P T ↔ r ∈ D ∧ ∀ t ∈ T, row t = r → t ∉ P := mem_filter

theorem mem_blockers {T : Finset V} {l : List V} {t : V} :
    t ∈ blockers adj T l ↔ t ∈ T ∧ ∃ a ∈ l, adj a t := by simp [blockers]

theorem mem_reached {O : Finset R} {T : Finset V} {l : List V} {r : R} :
    r ∈ reached row adj O T l ↔ r ∈ O ∨ ∃ t ∈ T, (∃ a ∈ l, adj a t) ∧ row t = r := by
  simp [reached, blockers, and_assoc]

theorem reached_mono {O : Finset R} {T : Finset V} {l l' : List V} (h : l ⊆ l') :
    reached row adj O T l ⊆ reached row adj O T l' := by
  intro r
  simp only [mem_reached]
  exact Or.imp_right fun ⟨t, ht, ⟨a, ha, hat⟩, hr⟩ ↦ ⟨t, ht, ⟨a, h ha, hat⟩, hr⟩

theorem Centers.take {P : Finset V} {O : Finset R} {T : Finset V} {l : List V}
    (h : Centers row adj P O T l) (m : ℕ) : Centers row adj P O T (l.take m) := by
  intro i hi
  have hi' : i < m ∧ i < l.length := by simpa using hi
  have := h i hi'.2
  rw [List.getElem_take, List.take_take, min_eq_left hi'.1.le]
  exact this

/-- A label blocks at most one center. -/
theorem Centers.unique {P : Finset V} {O : Finset R} {T : Finset V} {l : List V}
    (h : Centers row adj P O T l) {t : V} (ht : t ∈ T) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hit : adj l[i] t) (hjt : adj l[j] t) : i = j := by
  have key : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), adj l[i] t → adj l[j] t →
      ¬ i < j := fun {i j} hi hj hit hjt hij ↦
    (h j hj).2.2.1 t ht (mem_reached.mpr (.inr ⟨t, ht,
      ⟨l[i], List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩, hit⟩, rfl⟩)) hjt
  have := key hi hj hit hjt
  have := key hj hi hjt hit
  omega

/-- The numbers of blockers of the centers, followed by a large value. -/
noncomputable def signature (adj : V → V → Prop) (n : ℕ) (T : Finset V) (l : List V) :
    Lex (Fin (n + 1) → ℕ) :=
  toLex fun i ↦ if h : (i : ℕ) < l.length then #(blockers adj T [l[(i : ℕ)]]) else n + 1

theorem Partial.card_le [Fintype R] {T : Finset V} (h : Partial row adj T) : #T ≤ Fintype.card R :=
  Finset.card_le_card_of_injOn row (fun _ _ ↦ mem_univ _) fun _ hu _ hv e ↦ (h _ hu _ hv).2 e

/-- Exchange the label of one row. -/
noncomputable def exchange (row : V → R) (T : Finset V) (y : V) : Finset V :=
  insert y (T.filter fun t ↦ row t ≠ row y)

theorem mem_exchange {T : Finset V} {y t : V} :
    t ∈ exchange row T y ↔ t = y ∨ t ∈ T ∧ row t ≠ row y := by simp [exchange]

theorem Partial.exchange (symm : ∀ u v, adj u v → adj v u) (ne : ∀ u v, adj u v → row u ≠ row v)
    {T : Finset V} (h : Partial row adj T) {y : V} (hy : ∀ t ∈ T, ¬ adj y t) :
    Partial row adj (exchange row T y) := by
  intro u hu v hv
  rw [mem_exchange] at hu hv
  rcases hu with rfl | ⟨hu, hu'⟩ <;> rcases hv with rfl | ⟨hv, hv'⟩
  · exact ⟨fun e ↦ ne _ _ e rfl, fun _ ↦ rfl⟩
  · exact ⟨hy v hv, fun e ↦ absurd e.symm hv'⟩
  · exact ⟨fun e ↦ hy u hu (symm _ _ e), fun e ↦ absurd e hu'⟩
  · exact h u hu v hv

/-- What the search keeps: a partial transversal in the rows `D`, of old or marked labels, that
has a label in every row where `T₀` has one. -/
structure Allowed (row : V → R) (adj : V → V → Prop) (D : Finset R) (P T₀ T : Finset V) :
    Prop where
  part : Partial row adj T
  rows : ∀ t ∈ T, row t ∈ D
  labels : ∀ t ∈ T, t ∈ P ∨ t ∈ T₀
  kept : ∀ t ∈ T₀, ∃ s ∈ T, row s = row t

variable {D : Finset R} {P T₀ : Finset V}

theorem Allowed.exchange (symm : ∀ u v, adj u v → adj v u)
    (ne : ∀ u v, adj u v → row u ≠ row v) {T : Finset V} (h : Allowed row adj D P T₀ T) {y : V}
    (hyP : y ∈ P) (hyD : row y ∈ D) (hy : ∀ t ∈ T, ¬ adj y t) :
    Allowed row adj D P T₀ (exchange row T y) where
  part := h.part.exchange symm ne hy
  rows t ht := by
    rcases mem_exchange.mp ht with rfl | ⟨ht, -⟩
    exacts [hyD, h.rows t ht]
  labels t ht := by
    rcases mem_exchange.mp ht with rfl | ⟨ht, -⟩
    exacts [.inl hyP, h.labels t ht]
  kept t ht := by
    obtain ⟨s, hs, e⟩ := h.kept t ht
    by_cases hr : row s = row y
    · exact ⟨y, mem_exchange.mpr (.inl rfl), hr ▸ e⟩
    · exact ⟨s, mem_exchange.mpr (.inr ⟨hs, hr⟩), e⟩

theorem openRows_exchange {T : Finset V} {y : V} (hyP : y ∈ P) :
    openRows row D P (exchange row T y) = (openRows row D P T).erase (row y) := by
  ext r
  simp only [openRows, mem_filter, mem_erase, mem_exchange]
  constructor
  · rintro ⟨hr, h⟩
    have hne : r ≠ row y := fun e ↦ h y (.inl rfl) e.symm hyP
    exact ⟨hne, hr, fun t ht e ↦ h t (.inr ⟨ht, e ▸ hne⟩) e⟩
  · rintro ⟨hne, hr, h⟩
    refine ⟨hr, fun t ht e ↦ ?_⟩
    rcases ht with rfl | ⟨ht, -⟩
    exacts [absurd e.symm hne, h t ht e]

theorem Allowed.reached_subset {T : Finset V} (h : Allowed row adj D P T₀ T) (l : List V) :
    reached row adj (openRows row D P T) T l ⊆ D := by
  intro r hr
  rcases mem_reached.mp hr with hr | ⟨t, ht, -, rfl⟩
  exacts [(mem_filter.mp hr).1, h.rows t ht]

/-- A marked label in a reached row that fits everywhere improves the state. -/
theorem improve [Fintype R] (symm : ∀ u v, adj u v → adj v u) (ne : ∀ u v, adj u v → row u ≠ row v)
    {T : Finset V} {l : List V} (h : Allowed row adj D P T₀ T)
    (hl : Centers row adj P (openRows row D P T) T l) (hlen : l.length ≤ Fintype.card R + 1)
    {m : ℕ} {y : V} (hyP : y ∈ P)
    (hrow : row y ∈ reached row adj (openRows row D P T) T (l.take m))
    (hyl : ∀ a ∈ l.take m, ¬ adj y a) (hyT : ∀ t ∈ T, ¬ adj y t) :
    (∃ T', Allowed row adj D P T₀ T' ∧ #(openRows row D P T') < #(openRows row D P T)) ∨
    ∃ T' l', Allowed row adj D P T₀ T' ∧ openRows row D P T' = openRows row D P T ∧
      l'.length ≤ Fintype.card R + 1 ∧
      Centers row adj P (openRows row D P T) T' l' ∧
      signature adj (Fintype.card R) T' l' < signature adj (Fintype.card R) T l := by
  have hA := h.exchange symm ne hyP (h.reached_subset _ hrow) hyT
  by_cases hO : row y ∈ openRows row D P T
  · exact .inl ⟨_, hA, by rw [openRows_exchange hyP]; exact card_erase_lt_of_mem hO⟩
  right
  obtain ⟨t, htT, ⟨a, ha, hat⟩, hty⟩ := (mem_reached.mp hrow).resolve_left hO
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp ha
  have hjl : j < l.length := by omega
  have hjm : j < m := by omega
  have hOe : openRows row D P (exchange row T y) = openRows row D P T := by
    rw [openRows_exchange hyP, erase_eq_of_notMem hO]
  -- the conflicts of the first centers
  have hyc : ∀ i (hi : i < l.length), i ≤ j → ¬ adj l[i] y := fun i hi hij e ↦
    hyl _ (List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩) (symm _ _ e)
  have hsame : ∀ s, s ∈ T → row s = row y → s = t := fun s hs e ↦
    (h.part s hs t htT).2 (e.trans hty.symm)
  have hbl : ∀ i (hi : i < l.length), i < j → ∀ s,
      (s ∈ exchange row T y ∧ adj l[i] s) ↔ (s ∈ T ∧ adj l[i] s) := by
    intro i hi hij s
    rw [mem_exchange]
    constructor
    · rintro ⟨rfl | ⟨hs, -⟩, e⟩
      exacts [absurd e (hyc i hi hij.le), ⟨hs, e⟩]
    · rintro ⟨hs, e⟩
      refine ⟨.inr ⟨hs, fun e' ↦ ?_⟩, e⟩
      obtain rfl := hsame s hs e'
      exact hij.ne (hl.unique hs hi hjl e hat)
  have hre : ∀ i, i ≤ j → reached row adj (openRows row D P T) (exchange row T y) (l.take i)
      = reached row adj (openRows row D P T) T (l.take i) := by
    intro i hij
    ext r
    simp only [mem_reached]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨s, hs, ⟨a, ha, has⟩, hr⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
      exact ⟨s, ((hbl k (by omega) (by omega) s).mp ⟨hs, has⟩).1, ⟨_, ha, has⟩, hr⟩
    · rintro ⟨s, hs, ⟨a, ha, has⟩, hr⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
      exact ⟨s, ((hbl k (by omega) (by omega) s).mpr ⟨hs, has⟩).1, ⟨_, ha, has⟩, hr⟩
  refine ⟨exchange row T y, l.take (j + 1), hA, hOe, by simp; omega, ?_, ?_⟩
  · intro i hi
    have hi' : i < j + 1 ∧ i < l.length := by simpa using hi
    obtain ⟨h1, h2, h3, h4⟩ := hl i hi'.2
    rw [List.getElem_take, List.take_take, min_eq_left (by omega : i ≤ j + 1)]
    refine ⟨h1, ?_, ?_, h4⟩
    · rw [hre i (by omega)]; exact h2
    · rw [hre i (by omega)]
      intro s hs hr
      rcases mem_exchange.mp hs with rfl | ⟨hs, -⟩
      exacts [hyc i hi'.2 (by omega), h3 s hs hr]
  · refine ⟨⟨j, by omega⟩, fun i hi ↦ ?_, ?_⟩
    · have hij : (i : ℕ) < j := hi
      simp only [signature, Pi.toLex_apply]
      rw [dite_eq_left (by simp; omega), dite_eq_left (by omega)]
      congr 1
      ext s
      have := hbl i (by omega) hij s
      simpa [mem_blockers] using this
    · simp only [signature, Pi.toLex_apply]
      rw [dite_eq_left (by simp; omega), dite_eq_left hjl]
      refine card_lt_card ⟨fun s hs ↦ ?_, fun hss ↦ ?_⟩
      · simp only [mem_blockers, List.getElem_take, List.mem_singleton, exists_eq_left] at hs ⊢
        rcases mem_exchange.mp hs.1 with rfl | ⟨hs', -⟩
        exacts [absurd hs.2 (hyc j hjl le_rfl), ⟨hs', hs.2⟩]
      · have := hss (mem_blockers.mpr ⟨htT, l[j], by simp, hat⟩)
        rcases mem_exchange.mp (mem_blockers.mp this).1 with rfl | ⟨-, h'⟩
        exacts [(hyc j hjl le_rfl hat).elim, h' hty]

/-- The state at which the search is stuck. -/
structure Stuck (row : V → R) (adj : V → V → Prop) (D : Finset R) (P T₀ T : Finset V)
    (l : List V) : Prop where
  allowed : Allowed row adj D P T₀ T
  centers : Centers row adj P (openRows row D P T) T l
  blocked : ∀ i (h : i < l.length), ∃ t ∈ T, adj l[i] t
  stuck : ∀ y ∈ P, ¬ Fits row adj (openRows row D P T) T l y

/-- Centers with blockers are at most as many as the rows. -/
theorem length_le_card_blockers {O : Finset R} {T : Finset V} {l : List V}
    (hl : Centers row adj P O T l) (hb : ∀ i (h : i < l.length), ∃ t ∈ T, adj l[i] t) :
    l.length ≤ #(blockers adj T l) := by
  choose f hf hfa using hb
  have : #(univ : Finset (Fin l.length)) ≤ #(blockers adj T l) := by
    refine card_le_card_of_injOn (fun i ↦ f i i.2)
      (fun i _ ↦ mem_blockers.mpr ⟨hf _ _, _, List.getElem_mem i.2, hfa _ _⟩) fun i _ j _ e ↦ ?_
    have e' : f i i.2 = f j j.2 := e
    exact Fin.ext (hl.unique (hf i i.2) i.2 j.2 (hfa _ _) (e' ▸ hfa j j.2))
  simpa using this

/-- **The search ends.** From any partial transversal one reaches a state where it is stuck. -/
theorem exists_stuck [Fintype R] [Fintype V] (symm : ∀ u v, adj u v → adj v u)
    (ne : ∀ u v, adj u v → row u ≠ row v)
    (h₀ : Allowed row adj D P T₀ T₀) : ∃ T l, Stuck row adj D P T₀ T l := by
  -- fewest open rows
  obtain ⟨T₁, h₁, hmin⟩ := exists_min_image (univ.filter (Allowed row adj D P T₀))
    (fun T ↦ #(openRows row D P T)) ⟨T₀, by simpa using h₀⟩
  replace h₁ : Allowed row adj D P T₀ T₁ := by simpa using h₁
  replace hmin : ∀ T, Allowed row adj D P T₀ T → #(openRows row D P T₁) ≤ #(openRows row D P T) :=
    fun T hT ↦ hmin T (by simpa using hT)
  -- smallest signature
  let good : Finset V × List V → Prop := fun s ↦ Allowed row adj D P T₀ s.1 ∧
    openRows row D P s.1 = openRows row D P T₁ ∧ s.2.length ≤ Fintype.card R + 1 ∧
    Centers row adj P (openRows row D P T₁) s.1 s.2
  obtain ⟨⟨T, l⟩, ⟨hT, hO, hlen, hl⟩, hsig⟩ := (InvImage.wf
    (fun s : Finset V × List V ↦ signature adj (Fintype.card R) s.1 s.2) wellFounded_lt).has_min
    {s | good s} ⟨(T₁, []), h₁, rfl, by simp, fun i hi ↦ by simp at hi⟩
  have hsig' : ∀ T' l', good (T', l') →
      ¬ signature adj (Fintype.card R) T' l' < signature adj (Fintype.card R) T l :=
    fun T' l' h ↦ hsig (T', l') h
  rw [← hO] at hl
  have noimp : ∀ {m : ℕ} {y : V}, y ∈ P →
      row y ∈ reached row adj (openRows row D P T) T (l.take m) →
      (∀ a ∈ l.take m, ¬ adj y a) → ¬ ∀ t ∈ T, ¬ adj y t := by
    intro m y h1 h2 h3 h4
    rcases improve symm ne hT hl hlen h1 h2 h3 h4 with ⟨T', h', hlt⟩ | ⟨T', l', h', hO', a, b, c⟩
    · exact absurd (hmin T' h') (by rw [← hO]; omega)
    · exact hsig' T' l' ⟨h', hO'.trans hO, a, hO ▸ b⟩ c
  have hb : ∀ i (h : i < l.length), ∃ t ∈ T, adj l[i] t := by
    intro i hi
    by_contra hcon
    push Not at hcon
    exact noimp (m := i) (hl i hi).1 (hl i hi).2.1 (hl i hi).2.2.2 hcon
  refine ⟨T, l, hT, hl, hb, fun y hy hfit ↦ ?_⟩
  have hlt : l.length ≤ Fintype.card R := (length_le_card_blockers hl hb).trans
    ((card_le_card (filter_subset _ _)).trans hT.part.card_le)
  have hsome := noimp (m := l.length) hy (by simpa using hfit.1) (by simpa using hfit.2.2)
  refine hsig' T (l ++ [y]) ⟨hT, hO, by simp; omega, ?_⟩ ?_
  · rw [← hO]
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · rw [List.getElem_append_left h', List.take_append_of_le_length h'.le]
      exact hl i h'
    · simpa using ⟨hy, hfit⟩
  · refine ⟨⟨l.length, by omega⟩, fun i hi ↦ ?_, ?_⟩
    · have hi' : (i : ℕ) < l.length := hi
      simp only [signature, Pi.toLex_apply]
      rw [dite_eq_left (by simp; omega), dite_eq_left hi']
      simp [List.getElem_append_left hi']
    · simp only [signature, Pi.toLex_apply]
      rw [dite_eq_left (by simp), dite_eq_right (by simp)]
      exact Nat.lt_succ_of_le ((card_le_card (filter_subset _ _)).trans hT.part.card_le)

theorem Stuck.two_mul_card_blockers [Fintype R] {D : Finset R} {P T₀ T : Finset V} {l : List V}
    (h : Stuck row adj D P T₀ T l) : 2 * #(blockers adj T l) ≤ 2 * Fintype.card R :=
  Nat.mul_le_mul_left 2 ((card_le_card (filter_subset _ _)).trans h.allowed.part.card_le)

theorem allowed_empty (D : Finset R) (P : Finset V) : Allowed row adj D P ∅ ∅ where
  part := fun _ h ↦ absurd h (notMem_empty _)
  rows := fun _ h ↦ absurd h (notMem_empty _)
  labels := fun _ h ↦ absurd h (notMem_empty _)
  kept := fun _ h ↦ absurd h (notMem_empty _)

/-- Without open rows there is a marked label of `T` in each row of `D`. -/
theorem exists_of_openRows_eq_empty {D : Finset R} {P T : Finset V}
    (h : openRows row D P T = ∅) {r : R} (hr : r ∈ D) : ∃ t ∈ T, row t = r := by
  by_contra hcon
  push Not at hcon
  have : r ∈ openRows row D P T := mem_openRows.mpr ⟨hr, fun t ht e ↦ absurd e (hcon t ht)⟩
  rw [h] at this
  exact notMem_empty _ this

/-- An independent transversal. -/
def Full (row : V → R) (adj : V → V → Prop) (Y : Finset V) : Prop :=
  Partial row adj Y ∧ ∀ r, ∃ v ∈ Y, row v = r

theorem Full.card [Fintype R] {Y : Finset V} (h : Full row adj Y) : #Y = Fintype.card R := by
  refine le_antisymm h.1.card_le ?_
  have : (univ : Finset R) ⊆ Y.image row := fun r _ ↦ mem_image.mpr (h.2 r)
  simpa using (card_le_card this).trans card_image_le

/-- **Closing the reached rows.** If one row is open and has no label, and every center has only
one blocker, then any fitting label completes the reached rows. -/
theorem close {O : Finset R} {r : R} (hO : O = {r}) {T : Finset V} {l : List V}
    (symm : ∀ u v, adj u v → adj v u) (ne : ∀ u v, adj u v → row u ≠ row v)
    (hT : Partial row adj T) (hr : ∀ t ∈ T, row t ≠ r) (hl : Centers row adj P O T l)
    (hone : ∀ i (h : i < l.length), ∀ s ∈ T, ∀ t ∈ T, adj l[i] s → adj l[i] t → s = t)
    {u : V} (hu : Fits row adj O T l u) :
    ∃ X, Partial row adj X ∧ X.image row = reached row adj O T l ∧
      ∀ x ∈ X, x = u ∨ x ∈ T ∨ x ∈ l := by
  have key : ∀ m ≤ l.length, ∀ (y : V) (X : Finset V), Partial row adj X →
      X.image row = ((reached row adj O T l).erase r).erase (row y) → (∀ x ∈ X, ¬ adj y x) →
      row y ∈ reached row adj O T (l.take m) → (∀ a ∈ l.take m, ¬ adj y a) →
      (∀ i (h : i < l.length), i < m → ∀ x ∈ X, adj l[i] x → x ∈ T) →
      (∀ x ∈ insert y X, x = u ∨ x ∈ T ∨ x ∈ l) →
      ∃ X, Partial row adj X ∧ X.image row = reached row adj O T l ∧
        ∀ x ∈ X, x = u ∨ x ∈ T ∨ x ∈ l := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro hm y X hX hXr hyX hyr hyl hXl hlab
    have hyrow : ∀ x ∈ X, row x ≠ row y := fun x hx e ↦ by
      have := mem_image_of_mem row hx
      rw [hXr, e] at this
      exact notMem_erase _ _ this
    have hins : exchange row X y = insert y X := by
      rw [exchange, filter_true_of_mem hyrow]
    have hX' : Partial row adj (insert y X) := hins ▸ hX.exchange symm ne hyX
    have hyr' := reached_mono (row := row) (adj := adj) (O := O) (T := T)
      (List.take_subset m l) hyr
    have himg : (insert y X).image row = insert (row y) ((reached row adj O T l).erase r) := by
      rw [image_insert, hXr]
      ext s; simp only [mem_insert, mem_erase]; tauto
    by_cases h : row y = r
    · refine ⟨insert y X, hX', ?_, hlab⟩
      rw [himg, h, insert_erase (h ▸ hyr')]
    obtain ⟨t, htT, ⟨a, ha, hat⟩, hty⟩ :=
      (mem_reached.mp hyr).resolve_left (by simpa [hO] using h)
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp ha
    have hjl : j < l.length := by omega
    obtain ⟨-, h2, h3, h4⟩ := hl j hjl
    refine ih j (by omega) (by omega) l[j] ((insert y X).filter fun x ↦ row x ≠ row l[j])
      (fun u hu v hv ↦ hX' u (mem_filter.mp hu).1 v (mem_filter.mp hv).1) ?_ ?_ h2 h4 ?_ ?_
    · have : ((insert y X).filter fun x ↦ row x ≠ row l[j]).image row
          = ((insert y X).image row).erase (row l[j]) := by
        ext s
        simp only [mem_image, mem_filter, mem_erase]
        constructor
        · rintro ⟨x, ⟨hx, hne⟩, rfl⟩; exact ⟨hne, x, hx, rfl⟩
        · rintro ⟨hne, x, hx, rfl⟩; exact ⟨x, ⟨hx, hne⟩, rfl⟩
      rw [this, himg, insert_eq_of_mem (mem_erase.mpr ⟨h, hyr'⟩)]
    · intro x hx e
      rcases mem_insert.mp (mem_filter.mp hx).1 with rfl | hx
      · exact hyl _ ha (symm _ _ e)
      · obtain rfl := hone j hjl x (hXl j hjl (by omega) x hx e) t htT e hat
        exact hyrow x hx hty
    · intro i hi hij x hx e
      rcases mem_insert.mp (mem_filter.mp hx).1 with rfl | hx
      · exact absurd (symm _ _ e) (hyl _ (List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩))
      · exact hXl i hi (by omega) x hx e
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      exacts [.inr (.inr (List.getElem_mem hjl)), hlab x (mem_filter.mp hx).1]
  refine key l.length le_rfl u ((blockers adj T l).filter fun x ↦ row x ≠ row u)
    (fun a ha b hb ↦ hT a (mem_blockers.mp (mem_filter.mp ha).1).1 b
      (mem_blockers.mp (mem_filter.mp hb).1).1) ?_ ?_ (by simpa using hu.1)
    (by simpa using hu.2.2) ?_ ?_
  · ext s
    simp only [mem_image, mem_filter, mem_erase, mem_reached, mem_blockers, hO, mem_singleton]
    constructor
    · rintro ⟨x, ⟨⟨hx, a⟩, hne⟩, rfl⟩
      exact ⟨hne, hr x hx, .inr ⟨x, hx, a, rfl⟩⟩
    · rintro ⟨hne, hsr, h | ⟨x, hx, a, rfl⟩⟩
      exacts [absurd h hsr, ⟨x, ⟨⟨hx, a⟩, hne⟩, rfl⟩]
  · intro x hx
    obtain ⟨hx, -⟩ := mem_filter.mp hx
    exact hu.2.1 x (mem_blockers.mp hx).1 (mem_union_right _ (mem_image_of_mem _ hx))
  · intro i hi _ x hx _
    exact (mem_blockers.mp (mem_filter.mp hx).1).1
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    exacts [.inl rfl, .inr (.inl (mem_blockers.mp (mem_filter.mp hx).1).1)]

end ShortRows

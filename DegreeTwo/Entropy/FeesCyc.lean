module

public import DegreeTwo.Entropy.FeesRow
public import DegreeTwo.Entropy.LayoutRows

@[expose] public section

/-!
# The deletion fee of the two rows of a separate nine-cycle

`Layout.Good.cycFee`: the field `cycFee` of `Layout.Checks`. The two rows `A`, `B` are joined by the
edges 1-1, 1-0, 0-1 in local labels. The outside labels are `a = d A 2`, `b = br A`, `c = d B 2` and
the neighbours of the two spares. One label can meet both spares.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete DegreeTwo.Cover

variable {R : Type} [Fintype R] {G : Graph R}

theorem four_edges : ∀ a b : Label, linkB a b = false →
    ({(1, 1), (1, 0), (0, 1), (a, b)} : Finset (Label × Label)).card = 4 := by decide

namespace Layout

/-- What is needed of a separate nine-cycle with rows `A`, `B`. -/
structure Sep (L : Layout G) (A B : R) : Prop where
  ne : A ≠ B
  dA : L.d A 1 = L.lab B 1
  dB : L.d B 1 = L.lab A 1
  a2 : ∀ a, G.adj (L.d A 2) (L.lab A a) ↔ a = 0 ∨ a.val = 2
  c2 : ∀ a, G.adj (L.d B 2) (L.lab B a) ↔ a = 0 ∨ a.val = 2
  link : ∀ a b, G.adj (L.lab A a) (L.lab B b) ↔ linkB a b = true
  br : ∀ v, G.adj (L.br A) v ↔ v = L.lab A 2 ∨ v = L.lab B 2
  aB : (L.d A 2).1 ≠ B
  cA : (L.d B 2).1 ≠ A
  ab : (L.br A).1 ≠ (L.d A 2).1
  bc : (L.br A).1 ≠ (L.d B 2).1
  ac : (L.d A 2).1 ≠ (L.d B 2).1

variable {L : Layout G}

theorem Good.sep (h : L.Good) {A : R} (h2 : qtype G A = 2) (h1 : role G A = 1) :
    L.Sep A (L.d A 1).1 := by
  obtain ⟨p, hp, hm, e1, e2, hr, hn⟩ := h.mate A (1, 1) (by simp [wings]) ⟨h2, h1.ge⟩
  have hp1 : p = (1, 1) := by
    simp only [wings, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · rfl
    · have := hm.2; simp only at this hr; omega
  subst hp1
  simp only at hm e1 e2 hr hn
  obtain ⟨-, b2, -, -, b5, b6, b7⟩ := h.bridge A h2 h1
  generalize hB : (L.d A 1).1 = B at *
  have q2 : qtype G B = 2 := hm.1
  obtain ⟨a1, a2⟩ := h.d_two' h2
  obtain ⟨c1, c2⟩ := h.d_two' q2
  have ne : A ≠ B := fun e => G.cross ((a1 0).mpr (Or.inl rfl)) (hB.trans e.symm)
  have r12 : ∀ C, qtype G C = 2 → (L.d C 2).1 ≠ (L.d C 1).1 := fun C hC e =>
    absurd (h.d_row C 2 (by simp [L.dix_two hC]) 1 (by simp [L.dix_two hC]) e) (by decide)
  rw [e1] at a1
  rw [e2] at c1
  have l11 := G.symm ((a1 1).mpr (by decide))
  have l01 := G.symm ((a1 0).mpr (by decide))
  have l10 := (c1 0).mpr (by decide)
  refine ⟨ne, e1, e2, a2, c2, fun a b => ⟨fun e => ?_, fun e => ?_⟩, fun v => ?_, fun e =>
    r12 A h2 (e.trans hB.symm), fun e => ?_,
    b5, b6, b7⟩
  · by_contra hb
    rw [Bool.not_eq_true] at hb
    have hc := four_edges a b hb
    have hinj : Function.Injective fun p : Label × Label => (L.σ A p.1, L.σ B p.2) := by
      rintro ⟨p, q⟩ ⟨p', q'⟩ e
      obtain ⟨x, y⟩ := Prod.mk.inj e
      exact Prod.ext ((L.σ A).injective x) ((L.σ B).injective y)
    have hs : ({(1, 1), (1, 0), (0, 1), (a, b)} : Finset (Label × Label)).image
        (fun p => (L.σ A p.1, L.σ B p.2)) ⊆ link G A B := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      rw [mem_link]
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact l11
      · exact l10
      · exact l01
      · exact e
    have := card_le_card hs
    rw [card_image_of_injective _ hinj, hc] at this
    have := link_card_nine hn
    omega
  · have : (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
      revert e; revert a b; decide
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact l11
    · exact l10
    · exact l01
  · rw [← mem_nbrs, b2]
    simp
  · have := r12 B q2
    rw [e2] at this
    exact this e

/-- The outside labels at the slots of a separate nine-cycle. -/
def occC (L : Layout G) (A B : R) : ℕ → Option (Vertex R)
  | 0 => some (L.d A 2)
  | 1 => some (L.br A)
  | 2 => some (L.d B 2)
  | 3 => (nbrs G (L.lab A 3)).toList[0]?
  | 4 => (nbrs G (L.lab A 3)).toList[1]?
  | 5 => (nbrs G (L.lab B 3)).toList[0]?
  | 6 => (nbrs G (L.lab B 3)).toList[1]?
  | _ => none

/-- The labels of the two rows that each slot meets. -/
def slotC (L : Layout G) (A B : R) : ℕ → Finset (Vertex R)
  | 0 => {L.lab A 0, L.lab A 2}
  | 1 => {L.lab A 2, L.lab B 2}
  | 2 => {L.lab B 0, L.lab B 2}
  | 3 | 4 => {L.lab A 3}
  | 5 | 6 => {L.lab B 3}
  | _ => ∅

theorem occC_spec {A B : R} {s : ℕ} {v : Vertex R} (hs : L.occC A B s = some v) :
    (s = 0 ∧ v = L.d A 2) ∨ (s = 1 ∧ v = L.br A) ∨ (s = 2 ∧ v = L.d B 2) ∨
      (G.adj v (L.lab A 3) ∧ (nbrs G (L.lab A 3)).toList[s - 3]? = some v ∧ (s = 3 ∨ s = 4)) ∨
      (G.adj v (L.lab B 3) ∧ (nbrs G (L.lab B 3)).toList[s - 5]? = some v ∧ (s = 5 ∨ s = 6)) := by
  match s, hs with
  | 0, hs => exact Or.inl ⟨rfl, (Option.some.inj hs).symm⟩
  | 1, hs => exact Or.inr (Or.inl ⟨rfl, (Option.some.inj hs).symm⟩)
  | 2, hs => exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj hs).symm⟩))
  | 3, hs | 4, hs =>
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨G.symm (mem_nbrs.mp (nth_mem hs)), hs, by simp⟩)))
  | 5, hs | 6, hs =>
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨G.symm (mem_nbrs.mp (nth_mem hs)), hs, by simp⟩)))
  | s + 7, hs => exact absurd hs (by simp [occC])

omit [Fintype R] in
theorem lab_ne {A B : R} (h : A ≠ B) (a b : Label) : L.lab A a ≠ L.lab B b := fun e =>
  h (congrArg Prod.fst e)

omit [Fintype R] in
theorem lab_ne' {A : R} {a b : Label} (h : a ≠ b) : L.lab A a ≠ L.lab A b := fun e =>
  h (L.lab_cancel e)

omit [Fintype R] in
theorem mem_slotC {A B : R} (h : A ≠ B) {s : ℕ} (hs : s < 7) :
    (∀ a, L.lab A a ∈ L.slotC A B s ↔ (bdA.getD s 0).testBit a = true) ∧
      ∀ b, L.lab B b ∈ L.slotC A B s ↔ (bdB.getD s 0).testBit b = true := by
  have i : ∀ (C : R) (a b : Label), L.lab C a = L.lab C b ↔ a = b := fun C a b =>
    ⟨L.lab_cancel, fun e => by rw [e]⟩
  constructor <;> intro a <;> interval_cases s <;>
    simp only [slotC, mem_insert, mem_singleton, i, lab_ne h, lab_ne h.symm, or_false, false_or]
      <;> revert a <;> decide

section
variable {A B : R}

theorem Sep.not_a3 (h : L.Sep A B) :
    ¬ G.adj (L.d A 2) (L.lab A 3) ∧ ¬ G.adj (L.d A 2) (L.lab B 3) := by
  refine ⟨by rw [h.a2]; decide, fun e => ?_⟩
  rcases nbr_cases G ((h.a2 0).mpr (by decide)) ((h.a2 2).mpr (by decide))
    (lab_ne' (by decide)) e with c | c
  · exact lab_ne h.ne.symm _ _ c
  · exact lab_ne h.ne.symm _ _ c

theorem Sep.not_c3 (h : L.Sep A B) :
    ¬ G.adj (L.d B 2) (L.lab A 3) ∧ ¬ G.adj (L.d B 2) (L.lab B 3) := by
  refine ⟨fun e => ?_, by rw [h.c2]; decide⟩
  rcases nbr_cases G ((h.c2 0).mpr (by decide)) ((h.c2 2).mpr (by decide))
    (lab_ne' (by decide)) e with c | c
  · exact lab_ne h.ne _ _ c
  · exact lab_ne h.ne _ _ c

omit [Fintype R] in
theorem Sep.not_b3 (h : L.Sep A B) :
    ¬ G.adj (L.br A) (L.lab A 3) ∧ ¬ G.adj (L.br A) (L.lab B 3) := by
  constructor <;> rw [h.br] <;> rintro (c | c)
  · exact lab_ne' (by decide) c
  · exact lab_ne h.ne _ _ c
  · exact lab_ne h.ne.symm _ _ c
  · exact lab_ne' (by decide) c

/-- Two slots with the same label are equal, or belong to different spares. -/
theorem Sep.inj (h : L.Sep A B) {s t : ℕ} {v : Vertex R} (hs : L.occC A B s = some v)
    (ht : L.occC A B t = some v) :
    s = t ∨ (3 ≤ s ∧ s < 5 ∧ 5 ≤ t) ∨ (3 ≤ t ∧ t < 5 ∧ 5 ≤ s) := by
  have n1 := h.not_a3
  have n2 := h.not_b3
  have n3 := h.not_c3
  rcases occC_spec hs with ⟨e, ev⟩ | ⟨e, ev⟩ | ⟨e, ev⟩ | ⟨a, l1, e⟩ | ⟨a, l1, e⟩ <;>
    rcases occC_spec ht with ⟨f, fv⟩ | ⟨f, fv⟩ | ⟨f, fv⟩ | ⟨b, l2, f⟩ | ⟨b, l2, f⟩ <;>
    first
    | exact Or.inl (e.trans f.symm)
    | exact absurd (congrArg Prod.fst (ev.symm.trans fv)) h.ab
    | exact absurd (congrArg Prod.fst (fv.symm.trans ev)) h.ab
    | exact absurd (congrArg Prod.fst (ev.symm.trans fv)) h.bc
    | exact absurd (congrArg Prod.fst (fv.symm.trans ev)) h.bc
    | exact absurd (congrArg Prod.fst (ev.symm.trans fv)) h.ac
    | exact absurd (congrArg Prod.fst (fv.symm.trans ev)) h.ac
    | (rw [ev] at b; exact absurd b n1.1)
    | (rw [ev] at b; exact absurd b n1.2)
    | (rw [ev] at b; exact absurd b n2.1)
    | (rw [ev] at b; exact absurd b n2.2)
    | (rw [ev] at b; exact absurd b n3.1)
    | (rw [ev] at b; exact absurd b n3.2)
    | (rw [fv] at a; exact absurd a n1.1)
    | (rw [fv] at a; exact absurd a n1.2)
    | (rw [fv] at a; exact absurd a n2.1)
    | (rw [fv] at a; exact absurd a n2.2)
    | (rw [fv] at a; exact absurd a n3.1)
    | (rw [fv] at a; exact absurd a n3.2)
    | (have := nth_inj l1 l2; omega)
    | omega

theorem Sep.frame (h : L.Sep A B) : Frame G {A, B} 7 (L.occC A B) (L.slotC A B) := by
  have hinc : ∀ s v y, L.occC A B s = some v → y ∈ L.slotC A B s → y.1 ∈ ({A, B} : Finset R) ∧
      G.adj v y := by
    intro s v y hs hy
    rcases occC_spec hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, -, rfl | rfl⟩ |
      ⟨a, -, rfl | rfl⟩ <;>
      simp only [slotC, mem_insert, mem_singleton] at hy
    · rcases hy with rfl | rfl
      · exact ⟨by simp [lab], (h.a2 _).mpr (by decide)⟩
      · exact ⟨by simp [lab], (h.a2 _).mpr (by decide)⟩
    · rcases hy with rfl | rfl
      · exact ⟨by simp [lab], (h.br _).mpr (Or.inl rfl)⟩
      · exact ⟨by simp [lab], (h.br _).mpr (Or.inr rfl)⟩
    · rcases hy with rfl | rfl
      · exact ⟨by simp [lab], (h.c2 _).mpr (by decide)⟩
      · exact ⟨by simp [lab], (h.c2 _).mpr (by decide)⟩
    all_goals rw [hy]; exact ⟨by simp [lab], a⟩
  refine ⟨fun s v hs hv => ?_, fun s _ v y => hinc s v y, fun s hs7 t ht7 v y hs ht ys yt =>
    ?_, fun v y hv hy e => ?_⟩
  · rw [mem_insert, mem_singleton] at hv
    rcases occC_spec hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨a, -, -⟩ | ⟨a, -, -⟩
    · exact hv.elim (G.cross ((h.a2 0).mpr (by decide))) h.aB
    · exact hv.elim (G.cross ((h.br _).mpr (Or.inl rfl))) (G.cross ((h.br _).mpr (Or.inr rfl)))
    · exact hv.elim h.cA (G.cross ((h.c2 0).mpr (by decide)))
    · rcases hv with hv | hv
      · exact G.cross a hv
      · obtain ⟨b, rfl⟩ := L.exists_lab_of_row hv
        have k : ∀ b : Label, ¬ linkB ((3 : Label) : ℕ) b = true := by decide
        exact k b ((h.link 3 b).mp (G.symm a))
    · rcases hv with hv | hv
      · obtain ⟨b, rfl⟩ := L.exists_lab_of_row hv
        have k : ∀ b : Label, ¬ linkB b ((3 : Label) : ℕ) = true := by decide
        exact k b ((h.link b 3).mp a)
      · exact G.cross a hv
  · rcases h.inj hs ht with e | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · exact e
    all_goals
      exfalso
      have m1 : y = L.lab A 3 := by
        first
        | (interval_cases s <;> exact mem_singleton.mp ys)
        | (interval_cases t <;> exact mem_singleton.mp yt)
      have m2 : y = L.lab B 3 := by
        first
        | (interval_cases t <;> exact mem_singleton.mp yt)
        | (interval_cases s <;> exact mem_singleton.mp ys)
      exact lab_ne h.ne _ _ (m1.symm.trans m2)
  · have e' := G.symm e
    rw [mem_insert, mem_singleton, not_or] at hv
    rw [mem_insert, mem_singleton] at hy
    rcases hy with hy | hy <;> obtain ⟨a, rfl⟩ := L.exists_lab_of_row hy
    · fin_cases a
      · rcases nbr_cases G ((h.link 0 1).mpr (by decide)) (G.symm ((h.a2 0).mpr (by decide)))
          (fun c => h.aB (congrArg Prod.fst c).symm) e' with c | c
        · exact absurd (congrArg Prod.fst c) hv.2
        · exact ⟨0, by omega, by rw [c]; rfl, by simp [slotC]⟩
      · rcases nbr_cases G ((h.link 1 1).mpr (by decide)) ((h.link 1 0).mpr (by decide))
          (lab_ne' (by decide)) e' with c | c
        · exact absurd (congrArg Prod.fst c) hv.2
        · exact absurd (congrArg Prod.fst c) hv.2
      · rcases nbr_cases G (G.symm ((h.a2 2).mpr (by decide))) (G.symm ((h.br _).mpr (Or.inl rfl)))
          (fun c => h.ab (congrArg Prod.fst c).symm) e' with c | c
        · exact ⟨0, by omega, by rw [c]; rfl, by simp [slotC]⟩
        · exact ⟨1, by omega, by rw [c]; rfl, by simp [slotC]⟩
      · obtain ⟨i, hi, c⟩ := exists_nth (nbrs_card _) (mem_nbrs.mpr e')
        interval_cases i
        · exact ⟨3, by omega, c, by simp [slotC]⟩
        · exact ⟨4, by omega, c, by simp [slotC]⟩
    · fin_cases a
      · rcases nbr_cases G (G.symm ((h.link 1 0).mpr (by decide)))
          (G.symm ((h.c2 0).mpr (by decide)))
          (fun c => h.cA (congrArg Prod.fst c).symm) e' with c | c
        · exact absurd (congrArg Prod.fst c) hv.1
        · exact ⟨2, by omega, by rw [c]; rfl, by simp [slotC]⟩
      · rcases nbr_cases G (G.symm ((h.link 1 1).mpr (by decide)))
          (G.symm ((h.link 0 1).mpr (by decide)))
          (lab_ne' (by decide)) e' with c | c
        · exact absurd (congrArg Prod.fst c) hv.1
        · exact absurd (congrArg Prod.fst c) hv.1
      · rcases nbr_cases G (G.symm ((h.c2 2).mpr (by decide))) (G.symm ((h.br _).mpr (Or.inr rfl)))
          (fun c => h.bc (congrArg Prod.fst c).symm) e' with c | c
        · exact ⟨2, by omega, by rw [c]; rfl, by simp [slotC]⟩
        · exact ⟨1, by omega, by rw [c]; rfl, by simp [slotC]⟩
      · obtain ⟨i, hi, c⟩ := exists_nth (nbrs_card _) (mem_nbrs.mpr e')
        interval_cases i
        · exact ⟨5, by omega, c, by simp [slotC]⟩
        · exact ⟨6, by omega, c, by simp [slotC]⟩

omit [Fintype R] in
theorem slotC_card (h : A ≠ B) {s : ℕ} (hs : s < 7) :
    (if s < 3 then 2 else 1) ≤ (L.slotC A B s).card := by
  interval_cases s <;> simp only [slotC]
  · rw [card_pair (lab_ne' (by decide))]; decide
  · rw [card_pair (lab_ne h _ _)]; decide
  · rw [card_pair (lab_ne' (by decide))]; decide
  all_goals rw [card_singleton]; decide

/-- The number of completions on the two rows. -/
theorem Sep.ext_eq (h : L.Sep A B) {x : Choice ↥(({A, B} : Finset R)ᶜ)} (hx : OutLegal G {A, B} x)
    (y : Choice ↥({A, B} : Finset R)) : Delete.ext G {A, B} x =
      freeC (actM (L.occC A B) 7 (glue {A, B} x y)) := by
  have F := h.frame
  have mA : A ∈ ({A, B} : Finset R) := mem_insert_self _ _
  have mB : B ∈ ({A, B} : Finset R) := mem_insert_of_mem (mem_singleton_self _)
  let i : Label × Label → Choice ↥({A, B} : Finset R) := fun p r =>
    if r.1 = A then L.σ A p.1 else L.σ B p.2
  let j : Choice ↥({A, B} : Finset R) → Label × Label := fun y =>
    ((L.σ A).symm (y ⟨A, mA⟩), (L.σ B).symm (y ⟨B, mB⟩))
  have iA : ∀ p, i p ⟨A, mA⟩ = L.σ A p.1 := fun p => ite_eq_left rfl
  have iB : ∀ p, i p ⟨B, mB⟩ = L.σ B p.2 := fun p => ite_eq_right h.ne.symm
  have ij : ∀ y, i (j y) = y := by
    intro y
    funext ⟨r, hr⟩
    rcases mem_insert.mp hr with rfl | hr'
    · rw [iA]; simp [j]
    · obtain rfl := mem_singleton.mp hr'
      rw [iB]; simp [j]
  have ji : ∀ p, j (i p) = p := by
    intro p
    show ((L.σ A).symm (i p ⟨A, mA⟩), (L.σ B).symm (i p ⟨B, mB⟩)) = p
    rw [iA, iB]; simp
  have key : ∀ p, Legal G (glue {A, B} x (i p)) ↔ linkB p.1 p.2 = false ∧
      openB bdA (actM (L.occC A B) 7 (glue {A, B} x y)) p.1 = true ∧
      openB bdB (actM (L.occC A B) 7 (glue {A, B} x y)) p.2 = true := by
    intro p
    rw [F.legal_glue hx (i p), F.actM_glue x y (i p), openB_iff, openB_iff]
    refine and_congr ?_ ?_
    · constructor
      · intro hh
        have := hh ⟨A, mA⟩ ⟨B, mB⟩
        rw [iA, iB] at this
        rw [Bool.eq_false_iff]
        exact fun e => this ((h.link _ _).mpr e)
      · intro hh
        have n : ¬ G.adj (L.lab A p.1) (L.lab B p.2) := by rw [h.link, hh]; decide
        rintro ⟨r, hr⟩ ⟨r', hr'⟩ e
        rcases mem_insert.mp hr with rfl | h1 <;> rcases mem_insert.mp hr' with rfl | h1'
        · exact G.cross e rfl
        · obtain rfl := mem_singleton.mp h1'
          rw [iA, iB] at e; exact n e
        · obtain rfl := mem_singleton.mp h1
          rw [iA, iB] at e; exact n (G.symm e)
        · exact G.cross e ((mem_singleton.mp h1).trans (mem_singleton.mp h1').symm)
    · constructor
      · intro hh
        constructor <;> intro s hs hm <;> rw [Bool.eq_false_iff] <;> intro hb
        · have := hh s hs ((testBit_actM _ hs).mp hm) ⟨A, mA⟩
          rw [iA] at this
          exact this (((mem_slotC h.ne hs).1 _).mpr hb)
        · have := hh s hs ((testBit_actM _ hs).mp hm) ⟨B, mB⟩
          rw [iB] at this
          exact this (((mem_slotC h.ne hs).2 _).mpr hb)
      · rintro ⟨h1, h2⟩ s hs hm ⟨r, hr⟩ hb
        have hm' := (testBit_actM (n := 7) _ hs).mpr hm
        rcases mem_insert.mp hr with rfl | h3
        · rw [iA] at hb
          have := ((mem_slotC h.ne hs).1 _).mp hb
          rw [h1 s hs hm'] at this
          exact Bool.false_ne_true this
        · obtain rfl := mem_singleton.mp h3
          rw [iB] at hb
          have := ((mem_slotC h.ne hs).2 _).mp hb
          rw [h2 s hs hm'] at this
          exact Bool.false_ne_true this
  unfold Delete.ext freeC
  rw [Fintype.card_subtype]
  refine card_nbij' j i ?_ ?_ (fun y _ => ij y) (fun p _ => ji p)
  · intro y' hy'
    have := (mem_filter.mp hy').2
    rw [← ij y'] at this
    exact mem_filter.mpr ⟨mem_univ _, (key _).mp this⟩
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (key _).mpr (mem_filter.mp hp).2⟩

end

theorem Good.cycFee_row (h : L.Good) (hst : Stable G) {A : R} (h2 : qtype G A = 2)
    (h1 : role G A = 1) :
    0 ≤ ∑ x ∈ legal G, L.cycFee x A := by
  have S := h.sep h2 h1
  have hok := feesC_ok
  simp only [pairsOKC, List.all_eq_true, Bool.and_eq_true, decide_eq_true_iff,
    List.mem_range] at hok
  have hD : ({A, (L.d A 1).1} : Finset R).card < Fintype.card R := by
    refine card_lt_univ_of_notMem (x := (L.d A 2).1) fun e => ?_
    rw [mem_insert, mem_singleton] at e
    exact e.elim (G.cross ((S.a2 0).mpr (by decide))) S.aB
  refine fee_of_frame S.frame feesC
    (fun q hq => ⟨fun p hp => ⟨((hok q hq).1 p hp).1, ((hok q hq).1 p hp).2.1⟩,
      fun s hs => ((hok q hq).2 s hs).trans (slotC_card S.ne hs)⟩)
    (fun q hq p hp v e1 e2 => ?_) ⟨A, mem_insert_self _ _⟩ card_le_two hD hst _ 8 (by decide) freeC
    (fun m => pCycCost (recC m) - pCyc (recC m)) (fun x y hx => S.ext_eq hx y) (fun z hz => ?_)
      (fun m hm => ?_)
  · obtain ⟨-, -, n1, n2, n3⟩ := (hok q hq).1 p hp
    rcases S.inj e1 e2 with e | e | e
    · exact n1 e
    · exact n2 e
    · exact n3 e
  · have hon : ∀ s v, L.occC A (L.d A 1).1 s = some v →
      (Sel z v) = Act (L.occC A (L.d A 1).1) z s := fun s v hs =>
      propext ⟨fun e => ⟨v, hs, e⟩, fun ⟨w, hw, e⟩ => by
        rw [Option.some.inj (hs.symm.trans hw)]; exact e⟩
    have s1 : (stat G z (L.lab A 3) = 0) =
        (Act (L.occC A (L.d A 1).1) z 3 ∨ Act (L.occC A (L.d A 1).1) z 4) :=
      propext ((stat_eq_zero hz _).trans (act_list2 (nbrs_card _) z).symm)
    have s2 : (stat G z (L.lab (L.d A 1).1 3) = 0) =
        (Act (L.occC A (L.d A 1).1) z 5 ∨ Act (L.occC A (L.d A 1).1) z 6) :=
      propext ((stat_eq_zero hz _).trans (act_list2 (nbrs_card _) z).symm)
    have e : L.cycMask z A = recC (actM (L.occC A (L.d A 1).1) 7 z) := by
      unfold cycMask recC
      rw [bit_actM z (by omega), bit_actM z (by omega), bit_actM z (by omega),
        bit2_actM z (by omega) (by omega),
        bit2_actM z (by omega) (by omega)]
      simp only [s1, s2, hon 0 _ rfl, hon 1 _ rfl, hon 2 _ rfl]
    unfold Layout.cycFee
    rw [e]
  · rw [card_pair S.ne]
    exact feesC_fin m hm

/-- **The field `cycFee`.** -/
theorem Good.cycFee (h : L.Good) (hst : Stable G) : ∀ v, 0 ≤ ∑ x ∈ legal G, L.bridgeFee x v := by
  intro v
  unfold bridgeFee
  rw [sum_comm]
  exact sum_nonneg fun A hA =>
    h.cycFee_row hst (mem_filter.mp hA).2.1 (mem_filter.mp hA).2.2.1

end Layout
end DegreeTwo.Entropy

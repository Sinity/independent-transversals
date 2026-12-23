module

public import DegreeTwo.Entropy.Good
public import DegreeTwo.Entropy.FeesMove

@[expose] public section

/-!
# The deletion fee of a row with donors

`Layout.Good.fee`: the field `fee` of `Layout.Checks`.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete DegreeTwo.Cover

variable {R : Type} [Fintype R] {G : Graph R}

theorem stat_eq_zero {x : Choice R} (hx : Legal G x) (v : Vertex R) : stat G x v = 0 ↔
    ∃ y ∈ nbrs G v, Sel x y := by
  have hf : v.2 ∈ free G x v.1 ↔ ¬ ∃ y ∈ nbrs G v, Sel x y := by
    simp only [free, freeOn, mem_filter, mem_univ, true_and, mem_nbrs, not_exists, not_and,
      forall_true_left]
    constructor
    · rintro h ⟨j, b⟩ e (s : x j = b)
      exact h j (s ▸ e)
    · exact fun h j e => h _ e rfl
  unfold stat
  by_cases hs : Sel x v
  · rw [ite_eq_left hs]
    refine iff_of_false two_ne_zero ?_
    rintro ⟨⟨j, b⟩, e, (s : x j = b)⟩
    refine hx v.1 j ?_
    rw [show x v.1 = v.2 from hs, s]
    exact mem_nbrs.mp e
  · rw [ite_eq_right hs, if_congr hf rfl rfl]
    by_cases h : ∃ y ∈ nbrs G v, Sel x y <;> simp [h]

omit [Fintype R] in
/-- A selected label among the first `k` entries of the list of `s`. -/
theorem act_list {s : Finset (Vertex R)} {k : ℕ} (hk : s.card ≤ k) (x : Choice R) :
    (∃ i < k, ∃ v, s.toList[i]? = some v ∧ x v.1 = v.2) ↔ ∃ v ∈ s, Sel x v := by
  constructor
  · rintro ⟨i, _, v, hv, e⟩
    exact ⟨v, nth_mem hv, e⟩
  · rintro ⟨v, hv, e⟩
    obtain ⟨i, hi, h⟩ := exists_nth hk hv
    exact ⟨i, hi, v, h, e⟩

omit [Fintype R] in
theorem act_list1 {s : Finset (Vertex R)} (hk : s.card ≤ 1) (x : Choice R) :
    (∃ v, s.toList[0]? = some v ∧ x v.1 = v.2) ↔ ∃ v ∈ s, Sel x v := by
  rw [← act_list hk x]
  constructor
  · exact fun h => ⟨0, Nat.one_pos, h⟩
  · rintro ⟨i, hi, h⟩
    obtain rfl : i = 0 := by omega
    exact h

omit [Fintype R] in
theorem act_list2 {s : Finset (Vertex R)} (hk : s.card ≤ 2) (x : Choice R) :
    ((∃ v, s.toList[0]? = some v ∧ x v.1 = v.2) ∨ ∃ v, s.toList[1]? = some v ∧ x v.1 = v.2) ↔
      ∃ v ∈ s, Sel x v := by
  rw [← act_list hk x]
  constructor
  · rintro (h | h)
    · exact ⟨0, Nat.two_pos, h⟩
    · exact ⟨1, Nat.one_lt_two, h⟩
  · rintro ⟨i, hi, h⟩
    interval_cases i
    · exact Or.inl h
    · exact Or.inr h

theorem openB_iff {bd : List ℕ} {m a : ℕ} : openB bd m a = true ↔
    ∀ s < bd.length, m.testBit s = true → (bd.getD s 0).testBit a = false := by
  simp only [openB, List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff]
  refine forall₂_congr fun s _ => ?_
  cases m.testBit s <;> simp

omit [Fintype R] in
theorem bit_actM {occ : ℕ → Option (Vertex R)} {n s : ℕ} (z : Choice R) (hs : s < n) :
    bit (actM occ n z) s = if Act occ z s then 1 else 0 := by
  unfold bit
  exact if_congr (testBit_actM z hs) rfl rfl

omit [Fintype R] in
theorem bit2_actM {occ : ℕ → Option (Vertex R)} {n s t : ℕ} (z : Choice R) (hs : s < n)
    (ht : t < n) :
    bit2 (actM occ n z) s t = if Act occ z s ∨ Act occ z t then 1 else 0 := by
  unfold bit2
  exact if_congr (or_congr (testBit_actM z hs) (testBit_actM z ht)) rfl rfl

namespace Layout
variable (L : Layout G)

omit [Fintype R] in
theorem exists_lab_of_row {A : R} {v : Vertex R} (h : v.1 = A) : ∃ a, v = L.lab A a :=
  ⟨(L.σ A).symm v.2, Prod.ext h (by simp [lab])⟩

/-- The labels blocked by the slot `s`. -/
def slotL (A : R) (bd : List ℕ) (s : ℕ) : Finset (Vertex R) :=
  (univ.filter fun a : Label => (bd.getD s 0).testBit a = true).image (L.lab A)

omit [Fintype R] in
theorem mem_slotL {A : R} {bd : List ℕ} {s : ℕ} {a : Label} :
    L.lab A a ∈ L.slotL A bd s ↔ (bd.getD s 0).testBit a = true := by
  simp only [slotL, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨b, hb, e⟩ => L.lab_cancel e ▸ hb, fun h => ⟨a, h, rfl⟩⟩

/-- One deleted row, for any numbering of its outside neighbours. -/
theorem row_fee {A : R} {bd : List ℕ} {occ : ℕ → Option (Vertex R)} {l : List (ℕ × List (ℕ × ℕ))}
    (hlt : ∀ s v, occ s = some v → s < bd.length)
    (hnz : ∀ s < bd.length, ∃ a : Label, (bd.getD s 0).testBit a = true)
    (hinj : ∀ s t v, occ s = some v → occ t = some v → s = t)
    (hinc : ∀ s v, occ s = some v → ∀ a : Label, (bd.getD s 0).testBit a = true →
      G.adj v (L.lab A a))
    (hcov : ∀ v a, G.adj v (L.lab A a) → ∃ s, occ s = some v ∧ (bd.getD s 0).testBit a = true)
    (hl : pairsOK bd l = true) (hR : 1 < Fintype.card R)
    (hst : Stable G) (charge : Choice R → ℤ) (Φ : ℕ → ℤ)
    (hch : ∀ z, Legal G z → charge z = Φ (actM occ bd.length z))
    (hfin : ∀ m < 2 ^ bd.length, 2 * (wsurv l m : ℤ) ≤ wtot l * free1 bd m + free1 bd m * Φ m) :
    0 ≤ ∑ x ∈ legal G, charge x := by
  have F : Frame G {A} bd.length occ (L.slotL A bd) := by
    refine ⟨fun s v hv hA => ?_, fun s _ v y hv hy => ?_, fun s _ t _ v _ hs ht _ _ =>
      hinj s t v hs ht, fun v y _ hy e => ?_⟩
    · obtain ⟨a, ha⟩ := hnz s (hlt s v hv)
      exact G.cross (hinc s v hv a ha) (mem_singleton.mp hA)
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      exact ⟨mem_singleton_self A, hinc s v hv a (mem_filter.mp ha).2⟩
    · obtain ⟨a, rfl⟩ := L.exists_lab_of_row (mem_singleton.mp hy)
      obtain ⟨s, hs, ha⟩ := hcov v a e
      exact ⟨s, hlt s v hs, hs, L.mem_slotL.mpr ha⟩
  simp only [pairsOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_iff, List.mem_range] at hl
  refine fee_of_frame F l
    (fun q hq => ⟨fun p hp => ⟨((hl q hq).1 p hp).1, ((hl q hq).1 p hp).2.1⟩, fun s hs => ?_⟩)
    (fun q hq p hp v h1 h2 => ((hl q hq).1 p hp).2.2 (hinj _ _ v h1 h2)) (singleton_nonempty A)
    (by simp) (by rwa [card_singleton]) hst charge 1 one_pos (free1 bd) Φ (fun x y hx => ?_) hch ?_
  · refine le_trans ((hl q hq).2 s hs) (le_of_eq ?_)
    rw [slotL, card_image_of_injective _ fun a b => L.lab_cancel]
  · unfold Delete.ext free1
    rw [Fintype.card_subtype]
    refine card_nbij' (fun y => (L.σ A).symm (y ⟨A, mem_singleton_self A⟩))
      (fun a _ => L.σ A a) ?_ ?_ ?_ ?_
    · intro y' hy'
      have hy := (F.legal_glue hx y').mp (mem_filter.mp hy').2
      refine mem_filter.mpr ⟨mem_univ _, openB_iff.mpr fun s hs hm => ?_⟩
      rw [F.actM_glue x y y', testBit_actM _ hs] at hm
      have := hy.2 s hs hm ⟨A, mem_singleton_self A⟩
      rw [Bool.eq_false_iff]
      intro h
      refine this ?_
      have e := (L.mem_slotL (A := A)).mpr h
      simpa [lab] using e
    · intro a ha
      have ha' := openB_iff.mp (mem_filter.mp ha).2
      refine mem_filter.mpr
        ⟨mem_univ _, (F.legal_glue hx _).mpr ⟨fun r r' e => ?_, fun s hs hact r hr => ?_⟩⟩
      · exact G.cross e ((mem_singleton.mp r.2).trans (mem_singleton.mp r'.2).symm)
      · have hm := (testBit_actM (n := bd.length) _ hs).mpr hact
        rw [F.actM_glue x _ y] at hm
        have h1 := ha' s hs hm
        have e : ((r.1, L.σ A a) : Vertex R) = L.lab A a := Prod.ext (mem_singleton.mp r.2) rfl
        rw [show ((r.1, (fun _ => L.σ A a : Choice ↥({A} : Finset R)) r) : Vertex R) =
          L.lab A a from e, L.mem_slotL, h1] at hr
        exact Bool.false_ne_true hr
    · intro y' _
      funext r
      have : r = ⟨A, mem_singleton_self A⟩ := Subtype.ext (mem_singleton.mp r.2)
      subst this
      simp
    · intro a _
      simp
  · intro m hm
    rw [card_singleton, pow_one, one_mul]
    exact hfin m hm

/-! ## Type 2 -/

/-- The outside labels at the slots of a row of type 2. -/
def occ2 (A : R) : ℕ → Option (Vertex R)
  | 0 => some (L.d A 1)
  | 1 => some (L.d A 2)
  | 2 => ((nbrs G (L.lab A 1)).erase (L.d A 1)).toList[0]?
  | 3 => ((nbrs G (L.lab A 2)).erase (L.d A 2)).toList[0]?
  | 4 => (nbrs G (L.lab A 3)).toList[0]?
  | 5 => (nbrs G (L.lab A 3)).toList[1]?
  | _ => none

variable {L}

theorem dix_two (L : Layout G) {A : R} (h2 : qtype G A = 2) : L.dix A = {1, 2} := by
  rw [dix, ite_eq_right (by omega), ite_eq_left h2]

theorem dix_three (L : Layout G) {A : R} (h3 : qtype G A = 3) : L.dix A = {1, 2, 3} := by
  rw [dix, ite_eq_left h3]

theorem Good.donors_two (h : L.Good) {A : R} (h2 : qtype G A = 2) {v : Vertex R} :
    v ∈ donors G A ↔ v = L.d A 1 ∨ v = L.d A 2 := by
  rw [h.donors_eq A, L.dix_two h2]
  simp

theorem Good.d_two' (h : L.Good) {A : R} (h2 : qtype G A = 2) :
    (∀ a, G.adj (L.d A 1) (L.lab A a) ↔ a = 0 ∨ a.val = 1) ∧ ∀ a, G.adj (L.d A 2) (L.lab A a) ↔
      a = 0 ∨ a.val = 2 :=
  ⟨h.d_two A h2 1 (by simp [L.dix_two h2]), h.d_two A h2 2 (by simp [L.dix_two h2])⟩

theorem one_label (L : Layout G) {A : R} {v : Vertex R} (hv : v ∉ donors G A) {a b : Label}
    (ha : G.adj v (L.lab A a))
    (hb : G.adj v (L.lab A b)) : a = b := by
  by_contra hab
  exact hv (mem_donors_of_two (fun e => hab ((L.σ A).injective e)) ha hb)

theorem Good.occ2_spec (h : L.Good) {A : R} (h2 : qtype G A = 2) {s : ℕ} {v : Vertex R}
    (hs : L.occ2 A s = some v) :
    (s = 0 ∧ v = L.d A 1) ∨ (s = 1 ∧ v = L.d A 2) ∨ (v ∉ donors G A ∧
      ((s = 2 ∧ G.adj v (L.lab A 1)) ∨ (s = 3 ∧ G.adj v (L.lab A 2)) ∨
        (G.adj v (L.lab A 3) ∧ (nbrs G (L.lab A 3)).toList[s - 4]? = some v ∧ (s = 4 ∨ s = 5))))
          := by
  obtain ⟨d1, d2⟩ := h.d_two' h2
  match s, hs with
  | 0, hs => exact Or.inl ⟨rfl, (Option.some.inj hs).symm⟩
  | 1, hs => exact Or.inr (Or.inl ⟨rfl, (Option.some.inj hs).symm⟩)
  | 2, hs =>
    obtain ⟨n1, n2⟩ := mem_erase.mp (nth_mem hs)
    have n3 := G.symm (mem_nbrs.mp n2)
    refine Or.inr (Or.inr ⟨fun hd => ?_, Or.inl ⟨rfl, n3⟩⟩)
    rcases (h.donors_two h2).mp hd with e | e
    · exact n1 e
    · rw [e, d2] at n3; revert n3; decide
  | 3, hs =>
    obtain ⟨n1, n2⟩ := mem_erase.mp (nth_mem hs)
    have n3 := G.symm (mem_nbrs.mp n2)
    refine Or.inr (Or.inr ⟨fun hd => ?_, Or.inr (Or.inl ⟨rfl, n3⟩)⟩)
    rcases (h.donors_two h2).mp hd with e | e
    · rw [e, d1] at n3; revert n3; decide
    · exact n1 e
  | 4, hs | 5, hs =>
    have n3 := G.symm (mem_nbrs.mp (nth_mem hs))
    refine Or.inr (Or.inr ⟨fun hd => ?_, Or.inr (Or.inr ⟨n3, hs, by simp⟩)⟩)
    rcases (h.donors_two h2).mp hd with e | e
    · rw [e, d1] at n3; revert n3; decide
    · rw [e, d2] at n3; revert n3; decide
  | s + 6, hs => exact absurd hs (by simp [occ2])

theorem wing_erase (L : Layout G) {A : R} {j : ℕ} {a : Label} (e : G.adj (L.d A j) (L.lab A a)) :
    ((nbrs G (L.lab A a)).erase (L.d A j)).card ≤ 1 := by
  rw [card_erase_of_mem (mem_nbrs.mpr (G.symm e))]
  have := nbrs_card (G := G) (L.lab A a)
  omega

theorem Good.feeMask_two (h : L.Good) {A : R} (h2 : qtype G A = 2) {x : Choice R} (hx : Legal G x) :
    L.feeMask x A = rec2 (actM (L.occ2 A) 6 x) := by
  obtain ⟨d1, d2⟩ := h.d_two' h2
  have e3 : (stat G x (L.lab A 3) = 0) = (Act (L.occ2 A) x 4 ∨ Act (L.occ2 A) x 5) :=
    propext ((stat_eq_zero hx _).trans (act_list2 (nbrs_card _) x).symm)
  have w : ∀ (j : ℕ) (a : Label), G.adj (L.d A j) (L.lab A a) →
      ((∃ y ∈ nbrs G (L.lab A a), y ≠ L.d A j ∧ Sel x y) =
        ∃ v, ((nbrs G (L.lab A a)).erase (L.d A j)).toList[0]? = some v ∧ x v.1 = v.2) :=
          fun j a e => by
    refine propext (Iff.trans ?_ (act_list1 (L.wing_erase e) x).symm)
    simp only [mem_erase]
    exact ⟨fun ⟨y, a, b, c⟩ => ⟨y, ⟨b, a⟩, c⟩, fun ⟨y, ⟨b, a⟩, c⟩ => ⟨y, a, b, c⟩⟩
  have w1 : (∃ y ∈ nbrs G (L.lab A 1), y ≠ L.d A 1 ∧ Sel x y) = Act (L.occ2 A) x 2 :=
    w 1 1 ((d1 1).mpr (by decide))
  have w2 : (∃ y ∈ nbrs G (L.lab A 2), y ≠ L.d A 2 ∧ Sel x y) = Act (L.occ2 A) x 3 :=
    w 2 2 ((d2 2).mpr (by decide))
  have a0 : Sel x (L.d A 1) = Act (L.occ2 A) x 0 :=
    propext ⟨fun e => ⟨_, rfl, e⟩, fun ⟨v, hv, e⟩ => by rw [Option.some.inj hv]; exact e⟩
  have a1 : Sel x (L.d A 2) = Act (L.occ2 A) x 1 :=
    propext ⟨fun e => ⟨_, rfl, e⟩, fun ⟨v, hv, e⟩ => by rw [Option.some.inj hv]; exact e⟩
  unfold feeMask rec2
  rw [ite_eq_right (by omega), bit_actM x (by omega), bit_actM x (by omega), bit_actM x (by omega),
    bit_actM x (by omega),
    bit2_actM x (by omega) (by omega)]
  simp only [e3, w1, w2, a0, a1]

theorem Good.fee_two (h : L.Good) (hst : Stable G) {A : R} (h2 : qtype G A = 2) : 0 ≤ ∑ x ∈ legal G,
      L.fee x A := by
  obtain ⟨d1, d2⟩ := h.d_two' h2
  have i1 : 1 ∈ L.dix A := by simp [L.dix_two h2]
  have i2 : 2 ∈ L.dix A := by simp [L.dix_two h2]
  have d12 := h.d_ne i1 i2 (by decide)
  have m1 := (h.donors_two h2).mpr (Or.inl rfl)
  have m2 := (h.donors_two h2).mpr (Or.inr rfl)
  have hR : 1 < Fintype.card R := by
    have : (L.d A 1).1 ∉ ({A} : Finset R) := fun e =>
      G.cross ((d1 0).mpr (Or.inl rfl)) (mem_singleton.mp e)
    simpa using card_lt_univ_of_notMem this
  have hr : role G A < 3 := Nat.lt_succ_of_le (h.role_le A h2)
  refine L.row_fee (bd := bd2) (occ := L.occ2 A) (l := fees2 (role G A)) (A := A) ?_
    (by decide) ?_ ?_ ?_
    (fees2_ok _ hr) hR hst _ (fun m => pFee (role G A) (rec2 m)) (fun z hz => ?_)
      (fees2_fin _ hr)
  · intro s v hs
    show s < 6
    rcases h.occ2_spec h2 hs with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, e⟩⟩ <;> omega
  · intro s t v hs ht
    rcases h.occ2_spec h2 hs with ⟨e, ev⟩ | ⟨e, ev⟩ | ⟨nd, hs'⟩ <;>
      rcases h.occ2_spec h2 ht with ⟨f, fv⟩ | ⟨f, fv⟩ | ⟨nd', ht'⟩
    · rw [e, f]
    · exact absurd (ev.symm.trans fv) d12
    · exact absurd (ev ▸ m1) nd'
    · exact absurd (fv.symm.trans ev) d12
    · rw [e, f]
    · exact absurd (ev ▸ m2) nd'
    · exact absurd (fv ▸ m1) nd
    · exact absurd (fv ▸ m2) nd
    · rcases hs' with ⟨e, a⟩ | ⟨e, a⟩ | ⟨a, l1, e⟩ <;> rcases ht' with ⟨f, b⟩ | ⟨f, b⟩ | ⟨b, l2, f⟩
        <;>
        first
        | exact e.trans f.symm
        | exact absurd (L.one_label nd a b) (by decide)
        | (have := nth_inj l1 l2; omega)
  · intro s v hs a ha
    rcases h.occ2_spec h2 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨-, ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨e, -, rfl | rfl⟩⟩
    · rw [d1]; revert ha; revert a; decide
    · rw [d2]; revert ha; revert a; decide
    · have : a = 1 := by clear hs; revert ha; revert a; decide
      rw [this]; exact e
    · have : a = 2 := by clear hs; revert ha; revert a; decide
      rw [this]; exact e
    · have : a = 3 := by clear hs; revert ha; revert a; decide
      rw [this]; exact e
    · have : a = 3 := by clear hs; revert ha; revert a; decide
      rw [this]; exact e
  · intro v a e
    by_cases hv1 : v = L.d A 1
    · refine ⟨0, by rw [hv1]; rfl, ?_⟩
      rw [hv1, d1] at e
      revert e; revert a; decide
    by_cases hv2 : v = L.d A 2
    · refine ⟨1, by rw [hv2]; rfl, ?_⟩
      rw [hv2, d2] at e
      revert e; revert a; decide
    have e' := G.symm e
    fin_cases a
    · rcases nbr_cases G (G.symm ((d1 0).mpr (Or.inl rfl))) (G.symm ((d2 0).mpr (Or.inl rfl)))
        d12 e' with c | c
      · exact absurd c hv1
      · exact absurd c hv2
    · obtain ⟨i, hi, c⟩ :=
        exists_nth (L.wing_erase ((d1 1).mpr (by decide))) (mem_erase.mpr ⟨hv1, mem_nbrs.mpr e'⟩)
      obtain rfl : i = 0 := by omega
      exact ⟨2, c, by decide⟩
    · obtain ⟨i, hi, c⟩ :=
        exists_nth (L.wing_erase ((d2 2).mpr (by decide))) (mem_erase.mpr ⟨hv2, mem_nbrs.mpr e'⟩)
      obtain rfl : i = 0 := by omega
      exact ⟨3, c, by decide⟩
    · obtain ⟨i, hi, c⟩ := exists_nth (nbrs_card _) (mem_nbrs.mpr e')
      interval_cases i
      · exact ⟨4, c, by decide⟩
      · exact ⟨5, c, by decide⟩
  · show pFee _ _ = _
    rw [h.feeMask_two h2 hz]
    rfl

/-! ## Type 3 -/

/-- The outside labels at the slots of a row of type 3. -/
def occ3 (L : Layout G) (A : R) : ℕ → Option (Vertex R)
  | 0 => some (L.d A 1)
  | 1 => some (L.d A 2)
  | 2 => some (L.d A 3)
  | 3 => (nbrs G (L.lab A 3)).toList[0]?
  | 4 => (nbrs G (L.lab A 3)).toList[1]?
  | _ => none

theorem occ3_spec {A : R} {s : ℕ} {v : Vertex R} (hs : L.occ3 A s = some v) :
    (s < 3 ∧ v = L.d A (s + 1)) ∨
      (G.adj v (L.lab A 3) ∧ (nbrs G (L.lab A 3)).toList[s - 3]? = some v ∧ (s = 3 ∨ s = 4)) := by
  match s, hs with
  | 0, hs | 1, hs | 2, hs => exact Or.inl ⟨by omega, (Option.some.inj hs).symm⟩
  | 3, hs | 4, hs => exact Or.inr ⟨G.symm (mem_nbrs.mp (nth_mem hs)), hs, by simp⟩
  | s + 5, hs => exact absurd hs (by simp [occ3])

theorem Good.feeMask_three (h : L.Good) {A : R} (h3 : qtype G A = 3) {x : Choice R}
    (hx : Legal G x) :
    L.feeMask x A = rec3 (actM (L.occ3 A) 5 x) := by
  have e3 : (stat G x (L.lab A 3) = 0) = (Act (L.occ3 A) x 3 ∨ Act (L.occ3 A) x 4) :=
    propext ((stat_eq_zero hx _).trans (act_list2 (nbrs_card _) x).symm)
  have hon : ∀ s, s < 3 → (Sel x (L.d A (s + 1)) ↔ Act (L.occ3 A) x s) := by
    intro s hs
    interval_cases s <;>
      exact ⟨fun e => ⟨_, rfl, e⟩, fun ⟨v, hv, e⟩ => by rw [Option.some.inj hv]; exact e⟩
  have eh : hitsOn G univ x A = (if Act (L.occ3 A) x 0 then 1 else 0) +
      (if Act (L.occ3 A) x 1 then 1 else 0) +
      if Act (L.occ3 A) x 2 then 1 else 0 := by
    unfold hitsOn
    rw [h.donors_eq A, card_filter, sum_image fun i hi j hj e =>
      h.d_row A i hi j hj (congrArg Prod.fst e), L.dix_three h3,
      sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [mem_univ, true_and]
    rw [if_congr (hon 0 (by omega)) rfl rfl, if_congr (hon 1 (by omega)) rfl rfl,
      if_congr (hon 2 (by omega)) rfl rfl, add_assoc]
  unfold feeMask rec3
  rw [ite_eq_left h3, bit_actM x (by omega), bit_actM x (by omega), bit_actM x (by omega),
    bit2_actM x (by omega) (by omega), eh]
  simp only [e3]

theorem Good.fee_three (h : L.Good) (hst : Stable G) {A : R} (h3 : qtype G A = 3) :
    0 ≤ ∑ x ∈ legal G, L.fee x A := by
  have hi : ∀ s < 3, s + 1 ∈ L.dix A := by rw [L.dix_three h3]; decide
  have hd : ∀ s < 3, ∀ a, G.adj (L.d A (s + 1)) (L.lab A a) ↔ a ≠ 3 ∧ a.val ≠ s := fun s hs a => by
    rw [h.d_three A h3 _ (hi s hs) a]
    exact and_congr_right fun _ => not_congr Nat.add_right_cancel_iff
  have hR : 1 < Fintype.card R := by
    have : (L.d A (0 + 1)).1 ∉ ({A} : Finset R) := fun e =>
      G.cross ((hd 0 (by omega) 1).mpr (by decide)) (mem_singleton.mp e)
    simpa using card_lt_univ_of_notMem this
  have hro : role G A = 3 := ite_eq_left h3
  refine L.row_fee (bd := bd3) (occ := L.occ3 A) (l := fees3) (A := A) ?_ (by decide) ?_ ?_ ?_
    fees3_ok hR hst _ (fun m => pFee 3 (rec3 m)) (fun z hz => ?_) fees3_fin
  · intro s v hs
    show s < 5
    rcases occ3_spec hs with ⟨e, -⟩ | ⟨-, -, e⟩ <;> omega
  · intro s t v hs ht
    rcases occ3_spec hs with ⟨e, ev⟩ | ⟨a, l1, e⟩ <;> rcases occ3_spec ht with ⟨f, fv⟩ | ⟨b, l2, f⟩
    · have := h.d_row A _ (hi s e) _ (hi t f) (congrArg Prod.fst (ev.symm.trans fv))
      omega
    · rw [ev, hd s e] at b; exact absurd rfl b.1
    · rw [fv, hd t f] at a; exact absurd rfl a.1
    · have := nth_inj l1 l2; omega
  · intro s v hs a ha
    rcases occ3_spec hs with ⟨e, rfl⟩ | ⟨e, -, f⟩
    · rw [hd s e]
      clear hs
      revert ha; revert a; interval_cases s <;> decide
    · have : a = 3 := by
        rcases f with rfl | rfl <;> (revert ha; revert a; decide)
      rw [this]; exact e
  · intro v a e
    have e' := G.symm e
    have key : ∀ s < 3, ∀ t < 3, s ≠ t → a ≠ 3 → a.val ≠ s → a.val ≠ t → ∃ s, L.occ3 A s = some v ∧
        (bd3.getD s 0).testBit a = true := by
      intro s hs t ht hst h3 h4 h5
      have o : ∀ s < 3, a.val ≠ s → v = L.d A (s + 1) → ∃ s, L.occ3 A s = some v ∧
          (bd3.getD s 0).testBit a = true := by
        intro s hs h4 e
        refine ⟨s, ?_, ?_⟩
        · rw [e]; interval_cases s <;> rfl
        · clear e e' h5
          revert h3 h4; clear * - hs; revert a; interval_cases s <;> decide
      rcases nbr_cases G (G.symm ((hd s hs a).mpr ⟨h3, h4⟩)) (G.symm ((hd t ht a).mpr ⟨h3, h5⟩))
        (h.d_ne (hi s hs) (hi t ht) (by omega)) e' with c | c
      · exact o s hs h4 c
      · exact o t ht h5 c
    fin_cases a
    · exact key 1 (by omega) 2 (by omega) (by omega) (by decide) (by decide) (by decide)
    · exact key 0 (by omega) 2 (by omega) (by omega) (by decide) (by decide) (by decide)
    · exact key 0 (by omega) 1 (by omega) (by omega) (by decide) (by decide) (by decide)
    · obtain ⟨i, hi, c⟩ := exists_nth (nbrs_card _) (mem_nbrs.mpr e')
      interval_cases i
      · exact ⟨3, c, by decide⟩
      · exact ⟨4, c, by decide⟩
  · show pFee _ _ = _
    rw [h.feeMask_three h3 hz, hro]
    rfl

/-- **The field `fee`.** -/
theorem Good.fee (h : L.Good) (hst : Stable G) : ∀ A ∈ hubs L, 0 ≤ ∑ x ∈ legal G, L.fee x A := by
  intro A hA
  rcases h.qtype_cases A with h0 | h2 | h3
  · exact absurd h0 (mem_filter.mp hA).2
  · exact h.fee_two hst h2
  · exact h.fee_three hst h3

end Layout
end DegreeTwo.Entropy

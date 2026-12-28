import Ring.FourEquality
import Ring.TotalEquality
import Mathlib.Order.Partition.Finpartition

/-!
# Equality in terms of components

A system with equality for three rows is a disjoint union of saturated pairs of rows and of split rings.
With equality for four rows there are no pairs.
-/

open Finset

namespace Ring

open ExactRows ExactRows.System

variable {V : Type} [Fintype V] {n : ℕ} {G : System V n}

/-- The rows of `A` are one split ring of at least three rows. -/
def RingPart (G : System V n) (A : Finset (Fin n)) : Prop :=
  3 ≤ #A ∧ ∃ _ : NeZero #A, RingLike (part G A)

/-- The rows are partitioned without conflicts of positive weight between different parts, and every
part has the property `P`. -/
def Splits (G : System V n) (P : Finset (Fin n) → Prop) : Prop :=
  ∃ F : Finpartition (univ : Finset (Fin n)),
    (∀ A ∈ F.parts, ∀ i ∈ A, ∀ j, Link G i j → j ∈ A) ∧ ∀ A ∈ F.parts, P A

lemma exists_label (G : System V n) (i : Fin n) : ∃ x, 0 < G.w x ∧ G.row x = i := by
  by_contra! h
  have := G.mass i
  rw [sum_eq_zero fun x _ ↦ ?_] at this
  · norm_num at this
  · split_ifs with hr
    · exact le_antisymm (not_lt.mp fun h0 ↦ h x h0 hr) (G.pos x)
    · rfl

lemma exists_neighbour {x : V} (h : G.load x = 1) : ∃ y, 0 < G.w y ∧ G.edge x y := by
  by_contra! h0
  rw [System.load, sum_eq_zero fun y _ ↦ ?_] at h
  · exact zero_ne_one h
  · split_ifs with e
    · exact le_antisymm (not_lt.mp fun hy ↦ h0 y hy e) (G.pos y)
    · rfl

lemma Full.link {i j : Fin n} (h : Full G i j) : Link G i j := by
  obtain ⟨x, hx, hr⟩ := exists_label G i
  obtain ⟨h1, h2⟩ := h.2 x hx (.inl hr)
  obtain ⟨y, hy, e⟩ := exists_neighbour h1
  exact ⟨x, y, hx, hy, hr, (h2 y hy e).resolve_left fun h ↦ G.cross e (hr.trans h.symm), e⟩

lemma part_load_eq {A : Finset (Fin n)} (hA : ∀ i ∈ A, ∀ j, Link G i j → j ∈ A)
    (x : {x // G.row x ∈ A}) (hx : 0 < G.w x.1) : (part G A).load x = G.load x.1 := by
  classical
  let ι : {x // G.row x ∈ A} ↪ V := Function.Embedding.subtype _
  have h : (part G A).load x = ∑ y ∈ univ.map ι, if G.edge x.1 y then G.w y else 0 := by
    rw [sum_map, System.load]
    exact sum_congr rfl fun y _ ↦ if_congr Iff.rfl rfl rfl
  rw [h, System.load]
  refine sum_subset (subset_univ _) fun y _ hy ↦ ?_
  split_ifs with e
  · refine le_antisymm (not_lt.mp fun hy0 ↦ hy ?_) (G.pos y)
    exact mem_map.mpr ⟨⟨y, hA _ x.2 _ ⟨x.1, y, hx, hy0, rfl, rfl, e⟩⟩, mem_univ _, rfl⟩
  · rfl

lemma part_row {A : Finset (Fin n)} (x y : {x // G.row x ∈ A}) :
    (part G A).row x = (part G A).row y ↔ G.row x.1 = G.row y.1 := by
  change A.equivFin _ = A.equivFin _ ↔ _
  rw [A.equivFin.injective.eq_iff, Subtype.ext_iff]

lemma part_tight (h : Tight G) {A : Finset (Fin n)} (hA : ∀ i ∈ A, ∀ j, Link G i j → j ∈ A) :
    Tight (part G A) :=
  ⟨fun x hx ↦ (part_load_eq hA x hx).trans (h.1 _ hx),
    fun x y z hx hy hz e f ↦ (part_row y z).mpr (h.2 _ _ _ hx hy hz e f)⟩

/-- The classes of rows connected through links. -/
lemma exists_classes (G : System V n) : ∃ F : Finpartition (univ : Finset (Fin n)),
    (∀ A ∈ F.parts, ∀ i ∈ A, ∀ j, Link G i j → j ∈ A) ∧ ∀ A ∈ F.parts, Connected (part G A) := by
  classical
  let s : Setoid (Fin n) := ⟨Relation.ReflTransGen (Link G), fun _ ↦ .refl,
    fun h ↦ by
      induction h with
      | refl => exact .refl
      | tail _ h ih => exact .head h.symm ih, fun h k ↦ h.trans k⟩
  let F := Finpartition.ofSetoid s
  have key (A) (hA : A ∈ F.parts) (i) (hi : i ∈ A) (j) : j ∈ A ↔ Relation.ReflTransGen (Link G) i j := by
    rw [← F.part_eq_of_mem hA hi]
    exact Finpartition.mem_part_ofSetoid_iff_rel
  have closed (A) (hA : A ∈ F.parts) (i) (hi : i ∈ A) (j) (h : Link G i j) : j ∈ A :=
    (key A hA i hi j).mpr (.single h)
  refine ⟨F, closed, fun A hA B ⟨b, hb⟩ hB ↦ eq_univ_of_forall fun c ↦ ?_⟩
  obtain ⟨⟨i, hi⟩, rfl⟩ := A.equivFin.surjective b
  obtain ⟨⟨j, hj⟩, rfl⟩ := A.equivFin.surjective c
  have walk (k) (h : Relation.ReflTransGen (Link G) i k) : ∃ hk : k ∈ A, A.equivFin ⟨k, hk⟩ ∈ B := by
    induction h with
    | refl => exact ⟨hi, hb⟩
    | tail _ h ih =>
      obtain ⟨hk, h1⟩ := ih
      have hl := closed A hA _ hk _ h
      obtain ⟨x, y, hx, hy, rfl, rfl, e⟩ := h
      exact ⟨hl, hB _ h1 _ ⟨⟨x, hk⟩, ⟨y, hl⟩, hx, hy, rfl, rfl, e⟩⟩
  exact (walk j ((key A hA i hi j).mp hj)).2

/-- **Structure of the systems with equality for three rows.** -/
theorem Tight.splits (h : Tight G) :
    Splits G fun A ↦ (∃ i j, A = {i, j} ∧ Full G i j) ∨ RingPart G A := by
  classical
  obtain ⟨F, h1, h2⟩ := exists_classes G
  refine ⟨F, h1, fun A hA ↦ ?_⟩
  by_cases h3 : 3 ≤ #A
  · have : NeZero #A := ⟨by omega⟩
    exact .inr ⟨h3, this, ringLike_of_connected (part_tight h (h1 A hA)) h3 (h2 A hA)⟩
  · obtain ⟨i, hi⟩ := F.nonempty_of_mem_parts hA
    rcases h.split i with ⟨j, hj⟩ | ⟨j, k, hjk, hj, hk⟩
    · refine .inl ⟨i, j, (eq_of_subset_of_card_le ?_ ?_).symm, hj⟩
      · exact insert_subset hi (singleton_subset_iff.mpr (h1 A hA i hi j hj.link))
      · rw [card_pair hj.1]; omega
    · have ne {l} (hl : Half G i l) : i ≠ l := by
        obtain ⟨x, y, -, -, rfl, rfl, e⟩ := hl.link
        exact G.cross e
      refine absurd ?_ h3
      rw [← card_eq_three.mpr ⟨i, j, k, ne hj, ne hk, hjk, rfl⟩]
      exact card_le_card (insert_subset hi (insert_subset (h1 A hA i hi j hj.link)
        (singleton_subset_iff.mpr (h1 A hA i hi k hk.link))))

/-- In a ring of at least three rows, each row has conflicts with two rows. -/
lemma RingPart.other {A : Finset (Fin n)} (h : RingPart G A) {i : Fin n} (hi : i ∈ A) (j : Fin n) :
    ∃ x y, 0 < G.w x ∧ 0 < G.w y ∧ G.row x = i ∧ G.edge x y ∧ G.row y ≠ j := by
  obtain ⟨h3, _, e, up, h⟩ := h
  have pick (k : Fin #A) (b : Bool) : ∃ x, (relabel (part G A) e).row x = k ∧ up x = b := by
    by_contra! h0
    have := h.mass k b
    rw [sum_eq_zero fun x _ ↦ ite_eq_right fun hx ↦ h0 x hx.1 hx.2] at this
    exact zero_ne_one this
  let k := e (A.equivFin ⟨i, hi⟩)
  have row (x : {x // 0 < (part G A).w x}) (hx : (relabel (part G A) e).row x = k) :
      G.row x.1.1 = i := by
    have := A.equivFin.injective (e.injective hx)
    exact congrArg Subtype.val this
  obtain ⟨x, hx, hx'⟩ := pick k true
  obtain ⟨y, hy, hy'⟩ := pick (k + 1) false
  obtain ⟨u, hu, hu'⟩ := pick k false
  obtain ⟨v, hv, hv'⟩ := pick (k - 1) true
  have e1 : G.edge x.1.1 y.1.1 := (h.edge x y).mpr (.inl ⟨hx', hy', by rw [hx, hy]⟩)
  have e2 : G.edge u.1.1 v.1.1 := (h.edge u v).mpr (.inr ⟨hv', hu', by rw [hu, hv, sub_add_cancel]⟩)
  by_cases hj : G.row y.1.1 = j
  · refine ⟨u.1.1, v.1.1, u.2, v.2, row u hu, e2, fun hj' ↦ ?_⟩
    have h4 : (relabel (part G A) e).row y = (relabel (part G A) e).row v :=
      congrArg e ((part_row _ _).mpr (hj.trans hj'.symm))
    rw [hy, hv, eq_sub_iff_add_eq, add_assoc, add_eq_left] at h4
    have := congrArg Fin.val h4
    rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < #A),
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  · exact ⟨x.1.1, y.1.1, x.2, y.2, row x hx, e1, hj⟩

lemma tight_of_splits (hd : ∀ x, G.load x ≤ 1)
    (h : Splits G fun A ↦ (∃ i j, A = {i, j} ∧ Full G i j) ∨ RingPart G A) : Tight G := by
  classical
  obtain ⟨F, h1, h2⟩ := h
  have key (x : V) (hx : 0 < G.w x) : G.load x = 1 ∧ ∀ y z, 0 < G.w y → 0 < G.w z → G.edge x y →
      G.edge x z → G.row y = G.row z := by
    obtain ⟨A, hA, hr⟩ := F.exists_mem (mem_univ (G.row x))
    rcases h2 A hA with ⟨i, j, rfl, hij⟩ | ⟨h3, _, h4⟩
    · have hr' : G.row x = i ∨ G.row x = j := by simpa using hr
      obtain ⟨a, b⟩ := hij.2 x hx hr'
      refine ⟨a, fun y z hy hz e f ↦ ?_⟩
      have c1 := G.cross e
      have c2 := G.cross f
      rcases hr' with h | h <;> rcases b y hy e with h5 | h5 <;> rcases b z hz f with h6 | h6 <;>
        simp_all
    · have ht : Tight (part G A) := (three_eq_iff h3 fun x ↦ (part_load G A x).trans (hd _)).mp
        (h4.T_eq h3)
      have hy (y) (hy : 0 < G.w y) (e : G.edge x y) : G.row y ∈ A :=
        h1 A hA _ hr _ ⟨x, y, hx, hy, rfl, rfl, e⟩
      refine ⟨(part_load_eq (h1 A hA) ⟨x, hr⟩ hx).symm.trans (ht.1 _ hx), fun y z hy0 hz0 e f ↦ ?_⟩
      exact (part_row ⟨y, hy y hy0 e⟩ ⟨z, hy z hz0 f⟩).mp (ht.2 ⟨x, hr⟩ _ _ hx hy0 hz0 e f)
  exact ⟨fun x hx ↦ (key x hx).1, fun x y z hx hy hz ↦ (key x hx).2 y z hy hz⟩

/-- **Equality for three rows.** The rows split into saturated pairs and rings of at least three rows,
without conflicts between different parts. -/
theorem three_eq_iff_parts [DecidableEq V] (hn : 3 ≤ n) (hd : ∀ x, G.load x ≤ 1) :
    G.T 3 = ringValue n 3 ↔
      Splits G fun A ↦ (∃ i j, A = {i, j} ∧ Full G i j) ∨ RingPart G A :=
  (three_eq_iff hn hd).trans ⟨Tight.splits, tight_of_splits hd⟩

/-- **Equality for four rows.** The rows split into rings of at least three rows. -/
theorem four_eq_iff_parts [DecidableEq V] (hn : 5 ≤ n) (hd : ∀ x, G.load x ≤ 1) :
    G.T 4 = ringValue n 4 ↔ Splits G (RingPart G) := by
  rw [four_eq_iff hn hd]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨F, h1, h2⟩ := h.splits
    refine ⟨F, h1, fun A hA ↦ (h2 A hA).resolve_left ?_⟩
    rintro ⟨i, j, -, hij⟩
    obtain ⟨x, y, hx, hy, hr, e, hj⟩ := h' i j
    rcases (hij.2 x hx (.inl hr)).2 y hy e with h | h
    exacts [G.cross e (hr.trans h.symm), hj h]
  · rintro ⟨F, h1, h2⟩
    refine ⟨tight_of_splits hd ⟨F, h1, fun A hA ↦ .inr (h2 A hA)⟩, fun i j ↦ ?_⟩
    obtain ⟨A, hA, hi⟩ := F.exists_mem (mem_univ i)
    exact (h2 A hA).other hi j

end Ring

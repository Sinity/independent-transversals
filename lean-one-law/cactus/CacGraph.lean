import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Cacti

A graph is a cactus if two cycles with a common edge have the same edges. A cactus without a
separating vertex has at most two vertices or is a cycle.
-/

namespace Cactus
open SimpleGraph

variable {V : Type*}

/-- Two cycles with a common edge have the same edges. -/
def IsCactus (T : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄ (p : T.Walk u u) (q : T.Walk v v), p.IsCycle → q.IsCycle →
    ∀ e ∈ p.edges, e ∈ q.edges → ∀ e' ∈ p.edges, e' ∈ q.edges

lemma IsCactus.anti {T T' : SimpleGraph V} (h : IsCactus T) (hT : T' ≤ T) : IsCactus T' := by
  intro u v p q hp hq e he he' e' h'
  have := h (p.mapLe hT) (q.mapLe hT) (hp.mapLe hT) (hq.mapLe hT) e (by simpa using he)
    (by simpa using he') e' (by simpa using h')
  simpa using this

/-- forests are cacti -/
lemma isCactus_of_isAcyclic {T : SimpleGraph V} (h : T.IsAcyclic) : IsCactus T :=
  fun _ _ p _ hp => absurd hp (h p)

/-- `v` separates `Z` from another vertex of `B` -/
def Sep (T : SimpleGraph V) (B : Finset V) (v : V) (Z : Set V) : Prop :=
  v ∈ B ∧ Z ⊆ B ∧ Z.Nonempty ∧ v ∉ Z ∧ (∃ w ∈ B, w ∉ Z ∧ w ≠ v) ∧
    ∀ x ∈ Z, ∀ y, T.Adj x y → y ∈ Z ∨ y = v

/-- an edge whose ends are joined by a walk without this edge is on a cycle without new edges -/
lemma cycle_of_walk [DecidableEq V] {T : SimpleGraph V} {x y : V} (h : T.Adj x y) (p : T.Walk y x)
    (hp : s(x, y) ∉ p.edges) : ∃ q : T.Walk x x, q.IsCycle ∧ s(x, y) ∈ q.edges ∧
      ∀ e ∈ q.edges, e = s(x, y) ∨ e ∈ p.edges := by
  refine ⟨Walk.cons h p.bypass, ?_, by simp, fun e he => ?_⟩
  · rw [Walk.cons_isCycle_iff]
    exact ⟨p.bypass_isPath, fun h => hp (p.edges_bypass_subset_edges h)⟩
  · rw [Walk.edges_cons, List.mem_cons] at he
    exact he.imp id fun h => p.edges_bypass_subset_edges h

/-- the vertices that can be reached without the edges `E` -/
def cmpt (T : SimpleGraph V) (E : Set (Sym2 V)) (v : V) : Set V := {x | (T.deleteEdges E).Reachable v x}

lemma mem_cmpt_adj {T : SimpleGraph V} {E : Set (Sym2 V)} {v x y : V} (hx : x ∈ cmpt T E v)
    (h : T.Adj x y) (he : s(x, y) ∉ E) : y ∈ cmpt T E v :=
  hx.trans (Adj.reachable (by rw [deleteEdges_adj]; exact ⟨h, he⟩))

lemma cmpt_sub {T : SimpleGraph V} {B : Finset V} (hB : ∀ u v, T.Adj u v → u ∈ B ∧ v ∈ B)
    {E : Set (Sym2 V)} {v : V} (hv : v ∈ B) : cmpt T E v ⊆ B := by
  rintro x ⟨p⟩
  cases p.reverse with
  | nil => exact hv
  | cons h _ => exact (hB _ _ (deleteEdges_adj.1 h).1).1

/-- a walk without the edges `E` -/
lemma walk_of_cmpt {T : SimpleGraph V} {E : Set (Sym2 V)} {v x : V} (h : x ∈ cmpt T E v) :
    ∃ p : T.Walk v x, ∀ e ∈ p.edges, e ∉ E := by
  obtain ⟨p⟩ := h
  refine ⟨p.mapLe (deleteEdges_le E), fun e he => ?_⟩
  have he : e ∈ p.edges := by simpa using he
  have := p.edges_subset_edgeSet he
  rw [edgeSet_deleteEdges] at this
  exact this.2

/-- a component of the rest of the graph meets a cycle in one vertex -/
lemma one_vertex [DecidableEq V] {T : SimpleGraph V} (hc : IsCactus T) {c : V} {C : T.Walk c c}
    (hC : C.IsCycle) {v u : V} (hv : v ∈ C.support) (hu : u ∈ C.support)
    (h : u ∈ cmpt T {e | e ∈ C.edges} v) : u = v := by
  by_contra huv
  obtain ⟨P, hP⟩ := walk_of_cmpt h
  -- the cycle starts at `v`
  set C' := C.rotate v hv with hC'
  have cyc : C'.IsCycle := hC.rotate hv
  have ed : ∀ e, e ∈ C'.edges ↔ e ∈ C.edges := fun e => (C.rotate_edges v hv).mem_iff
  have hu' : u ∈ C'.support := by
    rw [hC', Walk.mem_support_rotate_iff]; exact hu
  set Q₁ := C'.takeUntil u hu' with hQ₁
  set Q₂ := C'.dropUntil u hu' with hQ₂
  have sp : C'.edges = Q₁.edges ++ Q₂.edges := by
    rw [← Walk.edges_append, C'.take_spec hu']
  have nd : (Q₁.edges ++ Q₂.edges).Nodup := by rw [← sp]; exact cyc.isTrail.edges_nodup
  rw [List.nodup_append] at nd
  obtain ⟨n1, -, dj⟩ := nd
  have ne2 : ∃ e, e ∈ Q₂.edges := by
    cases hq : Q₂ with
    | nil => exact absurd rfl huv
    | @cons _ w _ h p => exact ⟨s(u, w), by simp⟩
  obtain ⟨e₂, he₂⟩ := ne2
  cases hq : Q₁ with
  | nil => exact huv rfl
  | @cons _ x _ hx q =>
    have e1 : Q₁.edges = s(v, x) :: q.edges := by rw [hq, Walk.edges_cons]
    rw [e1] at n1 dj sp
    rw [List.nodup_cons] at n1
    have hin : s(v, x) ∈ C.edges := (ed _).1 (by rw [sp]; simp)
    obtain ⟨Z, z1, z2, z3⟩ := cycle_of_walk hx (q.append P.reverse) (by
      rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse]
      rintro (h | h)
      · exact n1.1 h
      · exact hP _ h hin)
    have := hc C' Z cyc z1 s(v, x) ((ed _).2 hin) z2 e₂ (by rw [sp]; simp [he₂])
    rcases z3 _ this with h | h
    · exact dj _ (by simp) _ he₂ h.symm
    · rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at h
      rcases h with h | h
      · exact dj _ (by simp [h]) _ he₂ rfl
      · exact hP _ h ((ed _).1 (by rw [sp]; simp [he₂]))

/-- **A cactus without a separating vertex is a cycle**, if it has at least three vertices. -/
theorem cactus_cases {T : SimpleGraph V} {B : Finset V}
    (hB : ∀ u v, T.Adj u v → u ∈ B ∧ v ∈ B) (h3 : 3 ≤ B.card) (hc : IsCactus T) {c : V}
    (cB : c ∈ B) : (∃ v Z, Sep T B v Z) ∨
      ∃ C : T.Walk c c, C.IsCycle ∧ (∀ x ∈ B, x ∈ C.support) ∧ ∀ x y, T.Adj x y → s(x, y) ∈ C.edges := by
  classical
  by_cases hS : ∃ v Z, Sep T B v Z
  · exact Or.inl hS
  right
  push Not at hS
  -- two more vertices
  have more : ∀ x y : V, ∃ w ∈ B, w ≠ x ∧ w ≠ y := fun x y => by
    by_contra h
    push Not at h
    have : B ⊆ {x, y} := fun w hw => by
      by_cases hx : w = x
      · simp [hx]
      · simp [h w hw hx]
    have := Finset.card_le_card this
    have := Finset.card_le_two (a := x) (b := y)
    omega
  -- there is an edge
  obtain ⟨x, y, hxy⟩ : ∃ x y, T.Adj x y := by
    by_contra h
    push Not at h
    obtain ⟨w, wB, hw, -⟩ := more c c
    obtain ⟨v, vB, hv, hv'⟩ := more c w
    exact hS v {c} ⟨vB, by simpa using cB, ⟨c, rfl⟩, by simpa using hv, ⟨w, wB, by simpa using hw, hv'.symm⟩,
      fun a _ b hab => absurd hab (h a b)⟩
  have xB := (hB _ _ hxy).1
  have yB := (hB _ _ hxy).2
  -- which is not a bridge
  have br : ∀ x y, T.Adj x y → y ∈ cmpt T {s(x, y)} x := by
    intro x y hxy
    by_contra hy
    have xB := (hB _ _ hxy).1
    have yB := (hB _ _ hxy).2
    have xX : x ∈ cmpt T {s(x, y)} x := Reachable.refl _
    have out : ∀ a ∈ cmpt T {s(x, y)} x, ∀ b, T.Adj a b → b ∉ cmpt T {s(x, y)} x → a = x ∧ b = y := by
      intro a ha b hab hb
      have : s(a, b) = s(x, y) := by
        by_contra h'
        exact hb (mem_cmpt_adj ha hab (by simpa using h'))
      rcases Sym2.eq_iff.1 this with h | h
      · exact h
      · rw [h.1] at ha; exact absurd ha hy
    obtain ⟨w, wB, wx, wy⟩ := more x y
    by_cases hw : w ∈ cmpt T {s(x, y)} x
    · refine hS x (cmpt T {s(x, y)} x \ {x}) ⟨xB, fun a ha => cmpt_sub hB xB ha.1, ⟨w, hw, wx⟩,
        fun h => h.2 rfl, ⟨y, yB, fun h => hy h.1, hxy.ne'⟩, fun a ha b hab => ?_⟩
      by_cases hb : b ∈ cmpt T {s(x, y)} x
      · by_cases hbx : b = x
        · exact Or.inr hbx
        · exact Or.inl ⟨hb, hbx⟩
      · exact absurd (out a ha.1 b hab hb).1 ha.2
    · refine hS y {a | a ∈ B ∧ a ∉ cmpt T {s(x, y)} x ∧ a ≠ y} ⟨yB, fun a ha => ha.1, ⟨w, wB, hw, wy⟩,
        fun h => h.2.2 rfl, ⟨x, xB, fun h => h.2.1 xX, hxy.ne⟩, fun a ha b hab => ?_⟩
      by_cases hb : b ∈ cmpt T {s(x, y)} x
      · exact absurd (out b hb a hab.symm ha.2.1).2 ha.2.2
      · by_cases hby : b = y
        · exact Or.inr hby
        · exact Or.inl ⟨(hB _ _ hab).2, hb, hby⟩
  -- so there is a cycle
  obtain ⟨P, hP⟩ := walk_of_cmpt (br x y hxy)
  obtain ⟨C, hC, -, -⟩ := cycle_of_walk hxy P.reverse (by
    rw [Walk.edges_reverse, List.mem_reverse]; exact fun h => hP _ h rfl)
  -- all components of the rest are single vertices
  set E : Set (Sym2 V) := {e | e ∈ C.edges} with hE
  have CB : ∀ v ∈ C.support, v ∈ B := fun v hv => by
    obtain ⟨w, hw⟩ : ∃ w, T.Adj v w := by
      have h1 : (C.rotate v hv).IsCycle := hC.rotate hv
      cases h2 : C.rotate v hv with
      | nil => rw [h2] at h1; exact absurd h1 Walk.not_isCycle_nil
      | cons h _ => exact ⟨_, h⟩
    exact (hB _ _ hw).1
  have third : ∀ v ∈ C.support, ∃ w ∈ C.support, w ≠ v := fun v hv => by
    have h1 : (C.rotate v hv).IsCycle := hC.rotate hv
    cases h2 : C.rotate v hv with
    | nil => rw [h2] at h1; exact absurd h1 Walk.not_isCycle_nil
    | @cons _ w _ h p =>
      refine ⟨w, ?_, h.ne'⟩
      have : w ∈ (C.rotate v hv).support := by rw [h2]; simp
      rwa [Walk.mem_support_rotate_iff] at this
  have single : ∀ v ∈ C.support, ∀ a ∈ cmpt T E v, a = v := by
    intro v hv a ha
    by_contra hav
    obtain ⟨w, hw, hwv⟩ := third v hv
    refine hS v (cmpt T E v \ {v}) ⟨CB v hv, fun a ha => cmpt_sub hB (CB v hv) ha.1, ⟨a, ha, hav⟩,
      fun h => h.2 rfl, ⟨w, CB w hw, fun h => hwv (one_vertex hc hC hv hw h.1), hwv⟩, fun x hx y hxy => ?_⟩
    by_cases hyv : y = v
    · exact Or.inr hyv
    left
    refine ⟨?_, hyv⟩
    by_cases he : s(x, y) ∈ E
    · exact absurd (one_vertex hc hC hv (C.fst_mem_support_of_mem_edges he) hx.1) hx.2
    · exact mem_cmpt_adj hx.1 hxy he
  have all : ∀ a ∈ B, a ∈ C.support := by
    intro a aB
    by_contra ha
    have hx : x ∈ C.support := C.start_mem_support
    obtain ⟨w, hw, hwx⟩ := third x hx
    have none : ∀ b ∈ cmpt T E a, b ∉ C.support := fun b hb hbC => by
      have := single b hbC a hb.symm
      rw [this] at ha; exact ha hbC
    refine hS x (cmpt T E a) ⟨CB x hx, cmpt_sub hB aB, ⟨a, Reachable.refl _⟩, fun h => none x h hx,
      ⟨w, CB w hw, fun h => none w h hw, hwx⟩, fun b hb d hbd => Or.inl (mem_cmpt_adj hb hbd fun he => ?_)⟩
    exact none b hb (C.fst_mem_support_of_mem_edges he)
  have hcC := all c cB
  refine ⟨C.rotate c hcC, hC.rotate hcC, fun a ha => ?_, fun a b hab => ?_⟩
  · rw [Walk.mem_support_rotate_iff]; exact all a ha
  · rw [(C.rotate_edges c hcC).mem_iff]
    by_contra he
    have := single a (all a (hB _ _ hab).1) b (mem_cmpt_adj (Reachable.refl _) hab he)
    exact hab.ne this.symm

end Cactus

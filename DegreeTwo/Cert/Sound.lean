module

public import DegreeTwo.Delete
public import DegreeTwo.Cert.Defs
public import DegreeTwo.Cert.Lemmas

@[expose] public section

/-!
# Deletion certificates: meaning

`Realizes G D B rows f` says that the rows `D` of the graph `G`, together with
their outside neighbours, look like the abstract boundary `B`. A certificate
accepted by `DegreeTwo.Cert.check` then yields the deletion inequality for `G`.
-/

noncomputable section
open Classical
namespace DegreeTwo.Cert
open DegreeTwo.Delete

variable {R : Type} [Fintype R]

/-- The deleted label numbered `a`: label `a % 4` of row `rows (a / 4)`. -/
def lab (rows : ℕ → R) (a : ℕ) : Vertex R :=
  (rows (a / 4), ⟨a % 4, Nat.mod_lt _ (by decide)⟩)

/-- The outside label attached to index `i` is chosen by `x`. -/
def Sel {D : Finset R} (f : ℕ → Option (Vertex ↥(Dᶜ))) (x : Choice ↥(Dᶜ)) (i : ℕ) : Prop :=
  ∃ u, f i = some u ∧ x u.1 = u.2

/-- `rows` numbers the deleted rows, `f` attaches an outside label (or nothing,
for a dummy) to each boundary index. -/
structure Realizes (G : Graph R) (D : Finset R) (B : Boundary) (rows : ℕ → R)
    (f : ℕ → Option (Vertex ↥(Dᶜ))) : Prop where
  card : D.card = B.k
  rows_inj : ∀ i < B.k, ∀ j < B.k, rows i = rows j → i = j
  rows_mem : ∀ r, r ∈ D ↔ ∃ i < B.k, rows i = r
  /-- distinct indices carry distinct outside labels -/
  f_inj : ∀ i j u, f i = some u → f j = some u → i = j
  f_lt : ∀ i u, f i = some u → i < B.D.length
  /-- `D[i]` is exactly the set of deleted neighbours of the label at `i` -/
  f_adj : ∀ i u, f i = some u → ∀ a < 4 * B.k,
    (a ∈ B.D.getD i [] ↔ G.adj (includeV u) (lab rows a))
  /-- every outside label with a deleted neighbour has an index -/
  cover : ∀ (u : Vertex ↥(Dᶜ)) (a : ℕ), a < 4 * B.k →
    G.adj (includeV u) (lab rows a) → ∃ i, f i = some u
  /-- conflicts inside the deleted rows are listed in `B.E` -/
  internal : ∀ a < 4 * B.k, ∀ a' < 4 * B.k,
    G.adj (lab rows a) (lab rows a') → (a, a') ∈ B.E ∨ (a', a) ∈ B.E
  /-- forbidden pairs are never chosen together by an independent outside choice -/
  forb : ∀ e ∈ B.forb, ∀ x : Choice ↥(Dᶜ), OutLegal G D x →
    ¬ (Sel f x e.1 ∧ Sel f x e.2)

variable {G : Graph R} {D : Finset R} {B : Boundary} {rows : ℕ → R}
  {f : ℕ → Option (Vertex ↥(Dᶜ))}

/-! ## Helpers -/

/-- The bit set of selected indices below `b`. -/
def selMask (P : ℕ → Prop) (b : ℕ) : ℕ := ∑ i ∈ Finset.range b, if P i then 2 ^ i else 0

lemma selMask_succ (P : ℕ → Prop) (b : ℕ) :
    selMask P (b + 1) = selMask P b + (if P b then 2 ^ b else 0) :=
  Finset.sum_range_succ _ _

lemma selMask_lt (P : ℕ → Prop) : ∀ b, selMask P b < 2 ^ b
  | 0 => by simp [selMask]
  | b+1 => by
      rw [selMask_succ, pow_succ]
      have := selMask_lt P b
      split_ifs <;> omega

lemma testBit_selMask (P : ℕ → Prop) :
    ∀ b j, (selMask P b).testBit j = true ↔ j < b ∧ P j
  | 0, j => by simp [selMask]
  | b+1, j => by
      rw [selMask_succ]
      have ih := testBit_selMask P b j
      have hlt := selMask_lt P b
      by_cases hb : P b
      · rw [ite_eq_left hb, Nat.add_comm]
        rcases Nat.lt_trichotomy j b with hj | rfl | hj
        · rw [Nat.testBit_two_pow_add_gt hj, ih]
          exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨hj, h.2⟩⟩
        · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
          simp [hb]
        · have hlt' : 2 ^ b + selMask P b < 2 ^ j :=
            calc 2 ^ b + selMask P b < 2 ^ (b + 1) := by rw [pow_succ]; omega
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
          rw [Nat.testBit_lt_two_pow hlt']
          simp only [Bool.false_eq_true, false_iff, not_and]
          intro h; omega
      · rw [ite_eq_right hb, Nat.add_zero, ih]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          rcases Nat.lt_or_ge j b with h | h
          · exact h
          · exfalso
            have : j = b := by omega
            subst this
            exact hb h2

namespace Realizes

lemma rows_mem' (h : Realizes G D B rows f) {j : ℕ} (hj : j < B.k) : rows j ∈ D :=
  (h.rows_mem _).mpr ⟨j, hj, rfl⟩

/-- The number of a deleted row. -/
def idx (h : Realizes G D B rows f) (r : ↥D) : ℕ :=
  Classical.choose ((h.rows_mem r.1).mp r.2)

lemma idx_spec (h : Realizes G D B rows f) (r : ↥D) : h.idx r < B.k ∧ rows (h.idx r) = r.1 :=
  Classical.choose_spec ((h.rows_mem r.1).mp r.2)

lemma idx_eq (h : Realizes G D B rows f) {j : ℕ} (hj : j < B.k) :
    h.idx ⟨rows j, h.rows_mem' hj⟩ = j :=
  h.rows_inj _ (h.idx_spec _).1 _ hj (h.idx_spec _).2

end Realizes

/-- The relation added by a move with index edges `es`. -/
def addRel (f : ℕ → Option (Vertex ↥(Dᶜ))) (es : List (ℕ × ℕ)) (x y : Vertex ↥(Dᶜ)) : Prop :=
  x.1 ≠ y.1 ∧ ∃ e ∈ es, (f e.1 = some x ∧ f e.2 = some y) ∨ (f e.1 = some y ∧ f e.2 = some x)

lemma len_le_contacts (h : Realizes G D B rows f) (hwf : wf B = true) {i : ℕ}
    {u : Vertex ↥(Dᶜ)} (hu : f i = some u) :
    (B.D.getD i []).length ≤ contacts G D (includeV u) := by
  have hi := h.f_lt i u hu
  have hmem : B.D.getD i [] ∈ B.D := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  simp only [wf, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwf
  obtain ⟨hlt, hcnt⟩ := hwf _ hmem
  have hnd : (B.D.getD i []).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro a
    by_cases ha : a ∈ B.D.getD i []
    · have := hcnt a ha
      rw [List.count_eq_countP]
      omega
    · rw [List.count_eq_zero_of_not_mem ha]; omega
  rw [← List.toFinset_card_of_nodup hnd]
  unfold contacts
  rw [← Finset.card_filter]
  let g : Vertex ↥D → ℕ := fun v => 4 * h.idx v.1 + v.2
  calc (B.D.getD i []).toFinset.card
      ≤ ((Finset.univ.filter fun v : Vertex ↥D =>
          G.adj (includeV u) (includeV v)).image g).card := by
        apply Finset.card_le_card
        intro a ha
        rw [List.mem_toFinset] at ha
        have ha4 := hlt a ha
        have hk : a / 4 < B.k := by omega
        rw [Finset.mem_image]
        refine ⟨(⟨rows (a / 4), h.rows_mem' hk⟩, ⟨a % 4, Nat.mod_lt _ (by decide)⟩), ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (h.f_adj i u hu a ha4).mp ha⟩
        · simp only [g]
          rw [h.idx_eq hk]
          omega
    _ ≤ _ := Finset.card_image_le

lemma deg_addRel_le (h : Realizes G D B rows f) (hwf : wf B = true) (es : List (ℕ × ℕ))
    (hb : ∀ i < B.D.length,
      es.countP (fun e => e.1 == i || e.2 == i) ≤ (B.D.getD i []).length)
    (x : Vertex ↥(Dᶜ)) : deg (addRel f es) x ≤ contacts G D (includeV x) := by
  unfold deg
  rw [← Finset.card_filter]
  by_cases hx : ∃ i0, f i0 = some x
  · obtain ⟨i0, hi0⟩ := hx
    let other : ℕ × ℕ → Option (Vertex ↥(Dᶜ)) := fun e => if e.1 = i0 then f e.2 else f e.1
    let L := (es.filter (fun e => e.1 == i0 || e.2 == i0)).map other
    calc (Finset.univ.filter (addRel f es x)).card ≤ L.toFinset.card := by
          apply Finset.card_le_card_of_injOn some
          · intro y hy
            have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
            obtain ⟨hne, e, he, hcase⟩ := hy'
            apply Finset.mem_coe.mpr
            rw [List.mem_toFinset, List.mem_map]
            refine ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, ?_⟩
            · rcases hcase with ⟨h1, _⟩ | ⟨_, h2⟩
              · have : e.1 = i0 := h.f_inj _ _ _ h1 hi0
                simp [this]
              · have : e.2 = i0 := h.f_inj _ _ _ h2 hi0
                simp [this]
            · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have : e.1 = i0 := h.f_inj _ _ _ h1 hi0
                simp [other, this, h2]
              · by_cases h3 : e.1 = i0
                · exfalso
                  rw [h3, hi0] at h1
                  exact hne (by rw [Option.some_inj.mp h1])
                · simp [other, h3, h1]
          · intro a _ b _ hab
            exact Option.some_inj.mp hab
      _ ≤ L.length := List.toFinset_card_le L
      _ = es.countP (fun e => e.1 == i0 || e.2 == i0) := by
          simp [L, List.countP_eq_length_filter]
      _ ≤ (B.D.getD i0 []).length := hb i0 (h.f_lt i0 x hi0)
      _ ≤ contacts G D (includeV x) := len_le_contacts h hwf hi0
  · have : Finset.univ.filter (addRel f es x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro y _ ⟨_, e, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
      · exact hx ⟨_, h1⟩
      · exact hx ⟨_, h2⟩
    rw [this]
    simp

/-- The move given by index edges `es`. -/
def move (h : Realizes G D B rows f) (hwf : wf B = true) (es : List (ℕ × ℕ))
    (hb : ∀ i < B.D.length,
      es.countP (fun e => e.1 == i || e.2 == i) ≤ (B.D.getD i []).length) : Move G D where
  add := addRel f es
  symm := by
    rintro x y ⟨hne, e, he, hc⟩
    exact ⟨Ne.symm hne, e, he, hc.symm⟩
  cross := fun hxy => hxy.1
  budget := deg_addRel_le h hwf es hb

/-- A move with a selected edge kills every choice. -/
lemma alive_of_legal (h : Realizes G D B rows f) {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < e.2) {x : Choice ↥(Dᶜ)}
    (hx : ∀ i j, ¬ addRel f es (i, x i) (j, x j)) (w : ℕ) :
    alive (selMask (Sel f x) B.D.length) (w, es.map edgeMask) = true := by
  unfold alive
  rw [List.all_eq_true]
  intro e' he'
  rw [List.mem_map] at he'
  obtain ⟨e, he, rfl⟩ := he'
  by_contra hne
  have heq : edgeMask e &&& selMask (Sel f x) B.D.length = edgeMask e := by simpa using hne
  obtain ⟨b1, b2⟩ := bits_of_edgeMask heq
  obtain ⟨u1, hu1, hx1⟩ := ((testBit_selMask _ _ _).mp b1).2
  obtain ⟨u2, hu2, hx2⟩ := ((testBit_selMask _ _ _).mp b2).2
  have hne12 : e.1 ≠ e.2 := Nat.ne_of_lt (hes e he)
  have hu : u1.1 ≠ u2.1 := by
    intro h12
    apply hne12
    apply h.f_inj e.1 e.2 u1 hu1
    rw [hu2]
    congr 1
    exact Prod.ext h12.symm (by rw [← hx1, ← hx2, h12])
  apply hx u1.1 u2.1
  refine ⟨hu, e, he, Or.inl ⟨?_, ?_⟩⟩
  · rw [hu1, hx1]
  · rw [hu2, hx2]

/-- Distinct legal abstract completions give distinct actual completions. -/
lemma legal_glue (h : Realizes G D B rows f) {x : Choice ↥(Dᶜ)} (hx : OutLegal G D x)
    {c : ℕ → Fin 4} (hleg : legal B.E (gen c B.k) = true)
    (hP : blockMask (gen c B.k) B.D 0 &&& selMask (Sel f x) B.D.length = 0) :
    Legal G (glue D x (fun r => c (h.idx r))) := by
  have vD : ∀ r (hr : r ∈ D), ∃ a ∈ gen c B.k, a < 4 * B.k ∧
      (r, glue D x (fun r => c (h.idx r)) r) = lab rows a := by
    intro r hr
    obtain ⟨hk, hrow⟩ := h.idx_spec ⟨r, hr⟩
    have hc4 := (c (h.idx ⟨r, hr⟩)).isLt
    refine ⟨4 * h.idx ⟨r, hr⟩ + c (h.idx ⟨r, hr⟩), mem_gen_of_lt c hk, by omega, ?_⟩
    simp only [glue, dite_eq_left hr, lab]
    refine Prod.ext ?_ ?_
    · show r = rows ((4 * h.idx ⟨r, hr⟩ + c (h.idx ⟨r, hr⟩)) / 4)
      rw [show (4 * h.idx ⟨r, hr⟩ + (c (h.idx ⟨r, hr⟩) : ℕ)) / 4 = h.idx ⟨r, hr⟩ by omega, hrow]
    · apply Fin.ext
      show (c (h.idx ⟨r, hr⟩) : ℕ) = (4 * h.idx ⟨r, hr⟩ + c (h.idx ⟨r, hr⟩)) % 4
      omega
  have vO : ∀ r (hr : r ∉ D), (r, glue D x (fun r => c (h.idx r)) r) =
      includeV ((⟨r, Finset.mem_compl.mpr hr⟩ : ↥(Dᶜ)), x ⟨r, Finset.mem_compl.mpr hr⟩) := by
    intro r hr
    simp [glue, hr, includeV]
  have hOD : ∀ u : Vertex ↥(Dᶜ), x u.1 = u.2 → ∀ a ∈ gen c B.k, a < 4 * B.k →
      ¬ G.adj (includeV u) (lab rows a) := by
    intro u hu a ha ha4 hadj
    obtain ⟨m, hm⟩ := h.cover u a ha4 hadj
    have hamem := (h.f_adj m u hm a ha4).mpr hadj
    have hb1 : (blockMask (gen c B.k) B.D 0).testBit m = true := by
      rw [testBit_blockMask, List.any_eq_true]
      exact ⟨a, hamem, List.contains_iff_mem.mpr ha⟩
    have hb2 : (selMask (Sel f x) B.D.length).testBit m = true :=
      (testBit_selMask _ _ _).mpr ⟨h.f_lt m u hm, u, hm, hu⟩
    have := congrArg (fun n => Nat.testBit n m) hP
    simp [hb1, hb2] at this
  intro i j hadj
  by_cases hi : i ∈ D <;> by_cases hj : j ∈ D
  · obtain ⟨a, ha, ha4, ea⟩ := vD i hi
    obtain ⟨a', ha', ha4', ea'⟩ := vD j hj
    rw [ea, ea'] at hadj
    have hall := List.all_eq_true.mp hleg
    rcases h.internal a ha4 a' ha4' hadj with hE | hE
    · have := hall _ hE
      simp [ha, ha'] at this
    · have := hall _ hE
      simp [ha, ha'] at this
  · obtain ⟨a, ha, ha4, ea⟩ := vD i hi
    rw [ea, vO j hj] at hadj
    exact hOD _ rfl a ha ha4 (G.symm hadj)
  · obtain ⟨a', ha', ha4', ea'⟩ := vD j hj
    rw [vO i hi, ea'] at hadj
    exact hOD _ rfl a' ha' ha4' hadj
  · rw [vO i hi, vO j hj] at hadj
    exact hx _ _ hadj

lemma countC_le_ext (h : Realizes G D B rows f) {x : Choice ↥(Dᶜ)} (hx : OutLegal G D x) :
    countC (mkOpts B) (selMask (Sel f x) B.D.length) ≤ ext G D x := by
  let S := selMask (Sel f x) B.D.length
  let L := ((completions B.k).filter (legal B.E)).filter
    (fun t => blockMask t B.D 0 &&& S == 0)
  have hcount : countC (mkOpts B) S = L.length := by
    simp only [countC, mkOpts, List.countP_eq_length_filter, List.filter_map,
      List.length_map, L]
    rfl
  have hnd : L.Nodup := ((nodup_completions B.k).filter _).filter _
  let ψ : Choice ↥D → List ℕ := fun y =>
    gen (fun j => if hj : rows j ∈ D then y ⟨rows j, hj⟩ else 0) B.k
  rw [hcount, ← List.toFinset_card_of_nodup hnd, ext, Fintype.card_subtype]
  calc L.toFinset.card
      ≤ ((Finset.univ.filter fun y => Legal G (glue D x y)).image ψ).card := by
        apply Finset.card_le_card
        intro t ht
        rw [List.mem_toFinset] at ht
        simp only [L, List.mem_filter] at ht
        obtain ⟨⟨htc, hleg⟩, hP⟩ := ht
        obtain ⟨c, rfl⟩ := mem_completions htc
        rw [Finset.mem_image]
        refine ⟨fun r => c (h.idx r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact legal_glue h hx hleg (by simpa using hP)
        · apply gen_congr
          intro j hj
          simp only [h.rows_mem' hj, dite_eq_left]
          rw [h.idx_eq hj]
    _ ≤ _ := Finset.card_image_le

/-- **Soundness of the checker.** Each weighted move of an accepted certificate, a list of pairs of
indices, gives a rewired graph on the remaining rows, and
`2^k · Σ w_i N(G_i) ≤ W · N(G)`. -/
theorem sound (h : Realizes G D B rows f) {mv : List WMove} {opts : List ℕ}
    {mm : List (ℕ × List ℕ)} {W : ℕ} (hc : check B mv opts mm W = true) :
    ∃ M : Fin mv.length → Move G D, (∀ i, (M i).add = addRel f (mv.get i).2) ∧
      2 ^ B.k * ∑ i, (mv.get i).1 * count (rewire (M i)) ≤ W * count G := by
  obtain ⟨hopts, hmm, hW, -, hwf, hbud, hok⟩ := check_spec hc
  subst hopts hmm
  simp only [budgetOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Nat.ble_eq] at hbud
  have hbud' : ∀ i : Fin mv.length,
      (∀ e ∈ (mv.get i).2, e.1 < e.2 ∧ e.2 < B.D.length) ∧
      ∀ j < B.D.length, (mv.get i).2.countP (fun e => e.1 == j || e.2 == j) ≤
        (B.D.getD j []).length := by
    intro i
    obtain ⟨h1, h2⟩ := hbud _ (List.get_mem _ _)
    exact ⟨h1, fun j hj => h2 j (List.mem_range.mpr hj)⟩
  let M : Fin mv.length → Move G D := fun i => move h hwf (mv.get i).2 (hbud' i).2
  refine ⟨M, fun _ => rfl, ?_⟩
  have hsum : ∑ i : Fin mv.length, (mv.get i).1 = W := by rw [hW, sum_get_fst]
  have hh : ∀ x : Choice ↥(Dᶜ), OutLegal G D x →
      2 ^ D.card * ∑ i, (if Legal (rewire (M i)) x then (mv.get i).1 else 0)
        ≤ (∑ i, (mv.get i).1) * ext G D x := by
    intro x hx
    rw [hsum, h.card]
    have hS := hok _ (selMask_lt (Sel f x) B.D.length)
    have hforb : forbHit B.forb (selMask (Sel f x) B.D.length) = false := by
      rw [Bool.eq_false_iff]
      intro hf
      unfold forbHit at hf
      rw [List.any_eq_true] at hf
      obtain ⟨e, he, hee⟩ := hf
      have heq : edgeMask e &&& selMask (Sel f x) B.D.length = edgeMask e := by
        simpa using hee
      obtain ⟨b1, b2⟩ := bits_of_edgeMask heq
      exact h.forb e he x hx
        ⟨((testBit_selMask _ _ _).mp b1).2, ((testBit_selMask _ _ _).mp b2).2⟩
    simp only [okAt, hforb, Bool.false_or, Nat.ble_eq] at hS
    have hsurv : ∑ i, (if Legal (rewire (M i)) x then (mv.get i).1 else 0) ≤
        survW (mkMoves mv) (selMask (Sel f x) B.D.length) := by
      rw [survW_mkMoves]
      have hfin := Fin.sum_univ_fun_getElem mv (fun m =>
        if alive (selMask (Sel f x) B.D.length) (m.1, m.2.map edgeMask) then m.1 else 0)
      rw [← hfin]
      apply Finset.sum_le_sum
      intro i _
      have hget : mv.get i = mv[i.1] := List.get_eq_getElem
      by_cases hL : Legal (rewire (M i)) x
      · have hA := alive_of_legal h (es := (mv.get i).2) (fun e he => ((hbud' i).1 e he).1)
          (x := x) (fun a b hab => hL a b (Or.inr hab)) (mv.get i).1
        rw [ite_eq_left hL, ← hget, ite_eq_left hA]
      · rw [ite_eq_right hL]
        exact Nat.zero_le _
    have hcnt := countC_le_ext h hx
    calc 2 ^ B.k * ∑ i, (if Legal (rewire (M i)) x then (mv.get i).1 else 0)
        ≤ 2 ^ B.k * survW (mkMoves mv) (selMask (Sel f x) B.D.length) :=
          Nat.mul_le_mul_left _ hsurv
      _ ≤ countC (mkOpts B) (selMask (Sel f x) B.D.length) * W := hS
      _ ≤ ext G D x * W := Nat.mul_le_mul_right _ hcnt
      _ = W * ext G D x := Nat.mul_comm _ _
  have key := Delete.deletion G D (fun i => (mv.get i).1) M hh
  rw [hsum, h.card] at key
  exact key

/-- If the bound holds for all graphs on the remaining rows, it holds for `G`. -/
theorem bound_of_cert (h : Realizes G D B rows f) {mv : List WMove} {opts : List ℕ}
    {mm : List (ℕ × List ℕ)} {W : ℕ} (hc : check B mv opts mm W = true)
    (hs : ∀ G' : Graph ↥(Dᶜ), Bound G') : Bound G := by
  obtain ⟨M, -, hM⟩ := sound h hc
  obtain ⟨-, -, hW, hWpos, -, -, -⟩ := check_spec hc
  have hsum : ∑ i : Fin mv.length, (mv.get i).1 = W := by rw [hW, sum_get_fst]
  have hk : B.k ≤ Fintype.card R := by
    rw [← h.card]; exact Finset.card_le_univ D
  have hcardc : Fintype.card ↥(Dᶜ) = Fintype.card R - B.k := by
    rw [Fintype.card_coe, Finset.card_compl, h.card]
  have hlow : 2 ^ B.k * (W * 2 ^ (Fintype.card R - B.k + 1)) ≤
      2 ^ B.k * ∑ i, (mv.get i).1 * count (rewire (M i)) := by
    apply Nat.mul_le_mul_left
    rw [← hsum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply Nat.mul_le_mul_left
    have := hs (rewire (M i))
    unfold Bound at this
    rwa [hcardc] at this
  have heq : 2 ^ B.k * (W * 2 ^ (Fintype.card R - B.k + 1)) = W * 2 ^ (Fintype.card R + 1) := by
    rw [Nat.mul_left_comm, ← pow_add]
    congr 2
    omega
  rw [heq] at hlow
  exact Nat.le_of_mul_le_mul_left (le_trans hlow hM) hWpos

end DegreeTwo.Cert

module

public import DegreeTwo.Equality.Marginal
public import DegreeTwo.Delete
public import Mathlib.GroupTheory.Perm.Support.Basic

@[expose] public section

/-!
# One deleted row

`ring_of_delete_lt`: if the graph left after deleting one row lies inside a ring on the other rows
and `G` has fewer than `2 ^ (n + 1) + 2 ^ (n - 5)` independent transversals, then `G` is a ring.
-/

noncomputable section
open Classical
namespace DegreeTwo

variable {R : Type} [Fintype R]

/-- A label has at most two neighbours. -/
theorem no_three (G : Graph R) {x y1 y2 y3 : Vertex R} (h1 : G.adj x y1) (h2 : G.adj x y2)
    (h3 : G.adj x y3) (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3) : False := by
  have hsub : (({y1, y2, y3} : Finset (Vertex R)) : Set (Vertex R)) ⊆ {y | G.adj x y} := by
    intro y hy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have h := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_eq_three.mpr ⟨y1, y2, y3, h12, h13, h23, rfl⟩] at h
  have := G.cap x
  omega

/-- Two neighbours are all neighbours. -/
theorem nbr_cases (G : Graph R) {x y1 y2 y : Vertex R} (h1 : G.adj x y1) (h2 : G.adj x y2)
    (h12 : y1 ≠ y2) (h : G.adj x y) : y = y1 ∨ y = y2 := by
  by_contra hc
  push Not at hc
  exact no_three G h1 h2 h h12 (Ne.symm hc.1) (Ne.symm hc.2)

namespace Equality
open DegreeTwo.Delete

/-! ## Splitting off one row -/

/-- The choice `x` on the other rows together with the label `c` of `r`. -/
def ins (r : R) (x : Choice ↥(({r} : Finset R)ᶜ)) (c : Label) : Choice R :=
  fun i => if h : i = r then c else x ⟨i, by simpa using h⟩

variable {r : R}

theorem out_ne (j : ↥(({r} : Finset R)ᶜ)) : j.val ≠ r := by
  have h := Finset.mem_compl.mp j.2
  simpa using h

@[simp] theorem ins_self (x : Choice ↥(({r} : Finset R)ᶜ)) (c : Label) : ins r x c r = c := by
  simp [ins]

@[simp] theorem ins_out (x : Choice ↥(({r} : Finset R)ᶜ)) (c : Label)
    (j : ↥(({r} : Finset R)ᶜ)) : ins r x c j.val = x j := by
  simp [ins, out_ne j]

/-- A choice on all rows is a choice on the other rows and a label of `r`. -/
def insEquiv (r : R) : Choice ↥(({r} : Finset R)ᶜ) × Label ≃ Choice R where
  toFun q := ins r q.1 q.2
  invFun z := (fun j => z j.val, z r)
  left_inv q := by
    refine Prod.ext (funext fun j => ?_) ?_ <;> simp
  right_inv z := by
    funext i
    by_cases h : i = r
    · subst h; simp
    · simp [ins, h]

/-- The labels of `r` that extend `x`. -/
def free (G : Graph R) (r : R) (x : Choice ↥(({r} : Finset R)ᶜ)) : Finset Label :=
  Finset.univ.filter fun c => Legal G (ins r x c)

theorem count_split (G : Graph R) (r : R) : count G = ∑ x, (free G r x).card := by
  rw [count_eq_card, Finset.card_filter, ← (insEquiv r).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [free, Finset.card_filter]
  rfl

theorem legal_ins {G : Graph R} {x : Choice ↥(({r} : Finset R)ᶜ)} {c : Label}
    (h1 : ∀ j k, ¬ G.adj (includeV (j, x j)) (includeV (k, x k)))
    (h2 : ∀ j, ¬ G.adj (r, c) (includeV (j, x j))) : Legal G (ins r x c) := by
  have hv : ∀ i, i ≠ r → ∃ j : ↥(({r} : Finset R)ᶜ), (i, ins r x c i) = includeV (j, x j) := by
    intro i hi
    refine ⟨⟨i, by simpa using hi⟩, ?_⟩
    simp [ins, hi, includeV]
  intro i j e
  by_cases hi : i = r
  · by_cases hj : j = r
    · exact G.cross e (hi.trans hj.symm)
    · obtain ⟨k, hk⟩ := hv j hj
      rw [hk, hi, ins_self] at e
      exact h2 k e
  · obtain ⟨k, hk⟩ := hv i hi
    rw [hk] at e
    by_cases hj : j = r
    · rw [hj, ins_self] at e
      exact h2 k (G.symm e)
    · obtain ⟨l, hl⟩ := hv j hj
      rw [hl] at e
      exact h1 k l e

/-! ## The count over the transversals of the smaller graph -/

variable {G : Graph R} {C : Graph ↥(({r} : Finset R)ᶜ)}

/-- The number of conflicts between the labels of `r` and the choice `x`. -/
def hit (G : Graph R) (r : R) (x : Choice ↥(({r} : Finset R)ᶜ)) : ℕ :=
  ∑ c : Label, ∑ v : Vertex ↥(({r} : Finset R)ᶜ),
    if G.adj (r, c) (includeV v) ∧ x v.1 = v.2 then 1 else 0

theorem four_le (hsub : ∀ x y, G.adj (includeV x) (includeV y) → C.adj x y)
    {x : Choice ↥(({r} : Finset R)ᶜ)} (hx : Legal C x) : 4 ≤ (free G r x).card + hit G r x := by
  have h4 : 4 = ∑ _c : Label, 1 := by simp
  rw [free, Finset.card_filter, hit, ← Finset.sum_add_distrib]
  conv_lhs => rw [h4]
  apply Finset.sum_le_sum
  intro c _
  by_cases hc : ∀ j, ¬ G.adj (r, c) (includeV (j, x j))
  · rw [ite_eq_left (legal_ins (fun j k e => hx j k (hsub _ _ e)) hc)]
    omega
  · push Not at hc
    obtain ⟨j, hj⟩ := hc
    have := Finset.single_le_sum (f := fun v : Vertex ↥(({r} : Finset R)ᶜ) =>
      if G.adj (r, c) (includeV v) ∧ x v.1 = v.2 then 1 else 0) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (j, x j))
    simp only [hj, and_self, ite_true] at this
    omega

theorem hit_sum (hu : Uniform C) :
    4 * ∑ x ∈ Finset.univ.filter (fun x => Legal C x), hit G r x ≤ 8 * count C := by
  have h1 : ∑ x ∈ Finset.univ.filter (fun x => Legal C x), hit G r x =
      ∑ c : Label, ∑ v : Vertex ↥(({r} : Finset R)ᶜ),
        if G.adj (r, c) (includeV v) then (through C v).card else 0 := by
    unfold hit
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G.adj (r, c) (includeV v)
    · simp only [h, true_and, ite_true]
      rw [← Finset.card_filter, Finset.filter_filter, through_card]
    · simp [h]
  rw [h1, Finset.mul_sum]
  have h2 : ∀ c : Label, 4 * ∑ v : Vertex ↥(({r} : Finset R)ᶜ),
      (if G.adj (r, c) (includeV v) then (through C v).card else 0) ≤ 2 * count C := by
    intro c
    have h3 : 4 * ∑ v : Vertex ↥(({r} : Finset R)ᶜ),
        (if G.adj (r, c) (includeV v) then (through C v).card else 0) =
        contacts G ({r} : Finset R)ᶜ (r, c) * count C := by
      rw [contacts, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs
      · rw [hu v, one_mul]
      · simp
    rw [h3]
    apply Nat.mul_le_mul_right
    have := split_cap G ({r} : Finset R) (r, c)
    omega
  refine le_trans (Finset.sum_le_sum fun c _ => h2 c) ?_
  simp only [Finset.sum_const, Finset.card_univ, Label, Fintype.card_fin, smul_eq_mul]
  omega

/-- The transversals of `C` account for twice their number. -/
theorem two_mul_le (hsub : ∀ x y, G.adj (includeV x) (includeV y) → C.adj x y) (hu : Uniform C) :
    2 * count C ≤ ∑ x ∈ Finset.univ.filter (fun x => Legal C x), (free G r x).card := by
  have h1 : ∑ x ∈ Finset.univ.filter (fun x => Legal C x), 4 ≤
      ∑ x ∈ Finset.univ.filter (fun x => Legal C x), ((free G r x).card + hit G r x) :=
    Finset.sum_le_sum fun x hx => four_le hsub (Finset.mem_filter.mp hx).2
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← count_eq_card] at h1
  have h2 := hit_sum (G := G) hu
  omega

/-- A box of transversals of `G` off `C`, all with the label `c` in `r`, counts on top of these. -/
theorem box_le (hsub : ∀ x y, G.adj (includeV x) (includeV y) → C.adj x y) (hu : Uniform C)
    {c : Label} {S : ↥(({r} : Finset R)ᶜ) → Finset Label}
    (hS : ∀ x, (∀ j, x j ∈ S j) → ¬ Legal C x ∧ Legal G (ins r x c)) :
    2 * count C + ∏ j, (S j).card ≤ count G := by
  obtain ⟨P, hP⟩ : ∃ P : Finset (Choice ↥(({r} : Finset R)ᶜ)), P = Fintype.piFinset S := ⟨_, rfl⟩
  have hmem : ∀ x ∈ P, ¬ Legal C x ∧ Legal G (ins r x c) := fun x hx =>
    hS x (Fintype.mem_piFinset.mp (hP ▸ hx))
  have hdisj : Disjoint (Finset.univ.filter fun x => Legal C x) P :=
    Finset.disjoint_left.mpr fun x h1 h2 => (hmem x h2).1 (Finset.mem_filter.mp h1).2
  have h1 : P.card ≤ ∑ x ∈ P, (free G r x).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun x hx => Finset.card_pos.mpr ⟨c, by simp [free, (hmem x hx).2]⟩
  have h2 := Finset.sum_le_sum_of_subset (f := fun x => (free G r x).card)
    (Finset.subset_univ ((Finset.univ.filter fun x => Legal C x) ∪ P))
  rw [Finset.sum_union hdisj, ← count_split] at h2
  rw [← Fintype.card_piFinset, ← hP]
  have h3 := two_mul_le hsub hu
  omega

/-- `r` has a neighbour. -/
theorem exists_nbr (hsub : ∀ x y, G.adj (includeV x) (includeV y) → C.adj x y)
    (hN : count G < 4 * count C) :
    ∃ (c : Label) (v : Vertex ↥(({r} : Finset R)ᶜ)), G.adj (r, c) (includeV v) := by
  by_contra hc
  push Not at hc
  have h1 : ∑ x ∈ Finset.univ.filter (fun x => Legal C x), 4 ≤
      ∑ x ∈ Finset.univ.filter (fun x => Legal C x), (free G r x).card := by
    apply Finset.sum_le_sum
    intro x hx
    have := four_le hsub (Finset.mem_filter.mp hx).2
    have h0 : hit G r x = 0 := by simp [hit, hc]
    omega
  have h3 := Finset.sum_le_sum_of_subset (f := fun x => (free G r x).card)
    (Finset.subset_univ (Finset.univ.filter (fun x => Legal C x)))
  rw [← count_split] at h3
  rw [Finset.sum_const, smul_eq_mul, ← count_eq_card] at h1
  omega

/-! ## The missing link -/

variable {σ : Equiv.Perm ↥(({r} : Finset R)ᶜ)}
  {p : ↥(({r} : Finset R)ᶜ) → (Label ≃ Bool × Fin 2)}

theorem ring_ne {S : Type} {C : Graph S} {σ : Equiv.Perm S} {p : S → (Label ≃ Bool × Fin 2)}
    (ha : RingAdj C σ p) (i : S) : σ i ≠ i := by
  intro h
  have := (ha i i ((p i).symm (true, 0)) ((p i).symm (false, 0))).mpr (.inl ⟨h, by simp, by simp⟩)
  exact C.cross this rfl

/-- What the count gives: only small boxes of transversals of `G` lie off the ring. -/
def Tight (G : Graph R) (C : Graph ↥(({r} : Finset R)ᶜ)) : Prop :=
  ∀ (c : Label) (S : ↥(({r} : Finset R)ᶜ) → Finset Label),
    (∀ x, (∀ j, x j ∈ S j) → ¬ Legal C x ∧ Legal G (ins r x c)) →
    ∏ j, (S j).card < 2 ^ (Fintype.card R - 5)

/-- A box with one label in each of two rows, and in every other row a label of a given direction
that is not adjacent to `c`: there are two of these, except in the rows of the at most two
neighbours of `c`. -/
theorem le_box (c : Label) (d : ↥(({r} : Finset R)ᶜ) → Bool) (i k : ↥(({r} : Finset R)ᶜ))
    {S : ↥(({r} : Finset R)ᶜ) → Finset Label} (h1 : ∀ j, (S j).Nonempty)
    (h2 : ∀ j, j ≠ i → j ≠ k → ∀ e, (p j e).1 = d j → ¬ G.adj (r, c) (includeV (j, e)) → e ∈ S j) :
    2 ^ (Fintype.card R - 5) ≤ ∏ j, (S j).card := by
  let N : Finset (Vertex ↥(({r} : Finset R)ᶜ)) :=
    Finset.univ.filter fun v => G.adj (r, c) (includeV v)
  have hN : N.card ≤ 2 := by
    have := split_cap G ({r} : Finset R) (r, c)
    have e : N.card = contacts G ({r} : Finset R)ᶜ (r, c) := by
      rw [contacts, ← Finset.card_filter]
    omega
  let B : Finset ↥(({r} : Finset R)ᶜ) := {i, k} ∪ N.image Prod.fst
  have hB : B.card ≤ 4 := by
    have a1 : B.card ≤ _ := Finset.card_union_le {i, k} (N.image Prod.fst)
    have a2 : ({i, k} : Finset ↥(({r} : Finset R)ᶜ)).card ≤ 2 := Finset.card_le_two
    have a3 : (N.image Prod.fst).card ≤ N.card := Finset.card_image_le
    omega
  have hcard : Fintype.card R - 5 ≤ Bᶜ.card := by
    rw [Finset.card_compl, Fintype.card_coe, Finset.card_compl, Finset.card_singleton]
    omega
  calc 2 ^ (Fintype.card R - 5) ≤ 2 ^ Bᶜ.card := Nat.pow_le_pow_right two_pos hcard
    _ = ∏ _j ∈ Bᶜ, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ j ∈ Bᶜ, (S j).card := by
      refine Finset.prod_le_prod fun j hj => ?_
      simp only [B, N, Finset.mem_compl, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists,
        not_and] at hj
      obtain ⟨⟨h3, h4⟩, h5⟩ := hj
      have hmem : ∀ ε, (p j).symm (d j, ε) ∈ S j := fun ε =>
        h2 j h3 h4 _ (by simp) fun e => h5 _ e rfl
      have hne : (p j).symm (d j, 0) ≠ (p j).symm (d j, 1) := fun h => by
        have := (p j).symm.injective h
        simp at this
      rw [← Finset.card_pair hne]
      refine Finset.card_le_card fun e he => ?_
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hmem 0
      · exact Finset.mem_singleton.mp he ▸ hmem 1
    _ ≤ ∏ j, (S j).card :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
        fun j _ _ => Finset.card_pos.mpr (h1 j)

/-- Both ends of a missing ring edge together meet every label of `r`. -/
theorem missing_cover (ha : RingAdj C σ p)
    (hsub : ∀ x y, G.adj (includeV x) (includeV y) → C.adj x y) (hT : Tight G C)
    {i : ↥(({r} : Finset R)ᶜ)} {a b : Label} (hpa : (p i a).1 = true) (hpb : (p (σ i) b).1 = false)
    (hm : ¬ G.adj (includeV (i, a)) (includeV (σ i, b))) (c : Label) :
    G.adj (r, c) (includeV (i, a)) ∨ G.adj (r, c) (includeV (σ i, b)) := by
  by_contra hc
  push Not at hc
  obtain ⟨hca, hcb⟩ := hc
  have hii := ring_ne ha i
  -- a direction for every row
  have hd : ∃ d : ↥(({r} : Finset R)ᶜ) → Bool, d i = true ∧ d (σ i) = false ∧
      (∀ j, d j = true → d (σ j) = false → j = i) ∧
      ∀ j, j ≠ i → j ≠ σ i → ∃ e, (p j e).1 = d j ∧ ¬ G.adj (r, c) (includeV (j, e)) := by
    by_cases hA : ∀ j, j ≠ i → j ≠ σ i → ∃ e, (p j e).1 = true ∧ ¬ G.adj (r, c) (includeV (j, e))
    · refine ⟨fun j => decide (j ≠ σ i), by simpa using hii.symm, by simp, ?_, ?_⟩
      · intro j _ h2
        have : σ j = σ i := by simpa using h2
        exact σ.injective this
      · intro j h1 h2
        obtain ⟨e, he, hn⟩ := hA j h1 h2
        exact ⟨e, by simp [he, h2], hn⟩
    by_cases hB : ∀ j, j ≠ i → j ≠ σ i → ∃ e, (p j e).1 = false ∧ ¬ G.adj (r, c) (includeV (j, e))
    · refine ⟨fun j => decide (j = i), by simp, by simpa using hii, ?_, ?_⟩
      · intro j h1 _
        simpa using h1
      · intro j h1 h2
        obtain ⟨e, he, hn⟩ := hB j h1 h2
        exact ⟨e, by simp [he, h1], hn⟩
    exfalso
    push Not at hA hB
    obtain ⟨j0, -, -, h0⟩ := hA
    obtain ⟨j1, -, -, h1⟩ := hB
    have e1 := h0 ((p j0).symm (true, 0)) (by simp)
    have e2 := h0 ((p j0).symm (true, 1)) (by simp)
    have e3 := h1 ((p j1).symm (false, 0)) (by simp)
    refine no_three G e1 e2 e3 ?_ ?_ ?_
    · intro h
      have := (p j0).symm.injective (congrArg Prod.snd h)
      simp at this
    · intro h
      have hj : j0 = j1 := Subtype.ext (congrArg Prod.fst h)
      subst hj
      have := (p j0).symm.injective (congrArg Prod.snd h)
      simp at this
    · intro h
      have hj : j0 = j1 := Subtype.ext (congrArg Prod.fst h)
      subst hj
      have := (p j0).symm.injective (congrArg Prod.snd h)
      simp at this
  obtain ⟨d, hdi, hds, hdu, hde⟩ := hd
  -- the choices in these directions that contain the missing edge and avoid the neighbours of `c`
  let S : ↥(({r} : Finset R)ᶜ) → Finset Label := fun j => Finset.univ.filter fun e =>
    (j = i → e = a) ∧ (j = σ i → e = b) ∧ (p j e).1 = d j ∧ ¬ G.adj (r, c) (includeV (j, e))
  have hS1 : ∀ j, (S j).Nonempty := by
    intro j
    by_cases h1 : j = i
    · subst h1
      exact ⟨a, by simp [S, hii.symm, hpa, hdi, hca]⟩
    by_cases h2 : j = σ i
    · subst h2
      exact ⟨b, by simp [S, hii, hpb, hds, hcb]⟩
    obtain ⟨e, he⟩ := hde j h1 h2
    exact ⟨e, by simp [S, h1, h2, he]⟩
  refine (le_box (G := G) (p := p) c d i (σ i) hS1 fun j h1 h2 e h3 h4 => by
    simp [S, h1, h2, h3, h4]).not_gt (hT c S fun x hx => ?_)
  have hx' : ∀ j, (j = i → x j = a) ∧ (j = σ i → x j = b) ∧
      (p j (x j)).1 = d j ∧ ¬ G.adj (r, c) (includeV (j, x j)) :=
    fun j => (Finset.mem_filter.mp (hx j)).2
  have hxi := (hx' i).1 rfl
  have hxs := (hx' (σ i)).2.1 rfl
  have hxj := fun j => (hx' j).2.2
  refine ⟨?_, legal_ins ?_ fun j => (hxj j).2⟩
  · intro hl
    apply hl i (σ i)
    rw [ha, hxi, hxs]
    exact .inl ⟨rfl, hpa, hpb⟩
  · have key : ∀ j k, G.adj (includeV (j, x j)) (includeV (k, x k)) → σ j = k →
        (p j (x j)).1 = true → (p k (x k)).1 = false → False := by
      intro j k e hjk h1 h2
      subst hjk
      rw [(hxj j).1] at h1
      rw [(hxj (σ j)).1] at h2
      have := hdu j h1 h2
      subst this
      rw [hxi, hxs] at e
      exact hm e
    intro j k e
    rcases (ha _ _ _ _).mp (hsub _ _ e) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact key j k e h1 h2 h3
    · exact key k j (G.symm e) h1 h2 h3

theorem halves : ∀ U V : Label → Bool, (∀ c, U c = true ∨ V c = true) →
    (Finset.univ.filter fun c => U c = true).card ≤ 2 →
    (Finset.univ.filter fun c => V c = true).card ≤ 2 →
    (∀ c, U c = !V c) ∧ ∃ c c', c ≠ c' ∧ U c = true ∧ U c' = true := by
  decide

theorem card_nbrs (G : Graph R) (v : Vertex R) (r : R) :
    (Finset.univ.filter fun c : Label => decide (G.adj (r, c) v) = true).card ≤ 2 := by
  refine le_trans ?_ (G.cap v)
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun c => (r, c)) _ _ (Set.toFinite _)
  · intro c hc
    have : G.adj (r, c) v := by simpa using hc
    exact G.symm this
  · intro c _ c' _ e
    exact congrArg Prod.snd e

/-- If two labels together meet every label of `r`, they split it, and have no other neighbour. -/
theorem split_of_cover {u v : Vertex R} (h : ∀ c, G.adj (r, c) u ∨ G.adj (r, c) v) :
    (∀ c, G.adj (r, c) u ↔ ¬ G.adj (r, c) v) ∧ (∀ y, G.adj u y → y.1 = r) := by
  obtain ⟨h1, c, c', hne, hc, hc'⟩ := halves (fun c => decide (G.adj (r, c) u))
    (fun c => decide (G.adj (r, c) v)) (by simpa using h) (card_nbrs G u r) (card_nbrs G v r)
  refine ⟨fun c => ?_, fun y hy => ?_⟩
  · have h3 := h1 c
    by_cases h2 : G.adj (r, c) v
    · simpa [h2] using h3
    · simpa [h2] using h3
  · simp only [decide_eq_true_eq] at hc hc'
    rcases nbr_cases G (G.symm hc) (G.symm hc') (fun e => hne (congrArg Prod.snd e))
      hy with rfl | rfl <;> rfl

/-- **The missing link.** Exactly one link of the ring is missing from `G`; its two pairs meet the
two halves `U` and `Uᶜ` of the row `r`. -/
theorem missing_link (ha : RingAdj C σ p)
    (hsub : ∀ x y, G.adj (includeV x) (includeV y) → C.adj x y) (hT : Tight G C)
    (hr : ∃ (c : Label) (v : Vertex ↥(({r} : Finset R)ᶜ)), G.adj (r, c) (includeV v)) :
    ∃ (i : ↥(({r} : Finset R)ᶜ)) (U : Label → Prop),
      (∀ a c, (p i a).1 = true → (G.adj (r, c) (includeV (i, a)) ↔ U c)) ∧
      (∀ b c, (p (σ i) b).1 = false → (G.adj (r, c) (includeV (σ i, b)) ↔ ¬ U c)) ∧
      (∀ a b, (p i a).1 = true → (p (σ i) b).1 = false →
        ¬ G.adj (includeV (i, a)) (includeV (σ i, b))) := by
  -- one missing edge
  have h1 : ∃ (i : ↥(({r} : Finset R)ᶜ)) (a b : Label), (p i a).1 = true ∧
      (p (σ i) b).1 = false ∧ ¬ G.adj (includeV (i, a)) (includeV (σ i, b)) := by
    obtain ⟨c, ⟨j, e⟩, hc⟩ := hr
    by_contra hno
    push Not at hno
    have hc' := G.symm hc
    have hrj : ∀ (k : ↥(({r} : Finset R)ᶜ)) (l : Label), ((r, c) : Vertex R) ≠ includeV (k, l) :=
      fun k l h => out_ne k (congrArg Prod.fst h).symm
    cases hp : (p j e).1 with
    | true =>
      have e1 := hno j e ((p (σ j)).symm (false, 0)) hp (by simp)
      have e2 := hno j e ((p (σ j)).symm (false, 1)) hp (by simp)
      refine no_three G hc' e1 e2 (hrj _ _) (hrj _ _) fun h => ?_
      have := (p (σ j)).symm.injective (congrArg Prod.snd h)
      simp at this
    | false =>
      obtain ⟨i, rfl⟩ := σ.surjective j
      have e1 := G.symm (hno i ((p i).symm (true, 0)) e (by simp) hp)
      have e2 := G.symm (hno i ((p i).symm (true, 1)) e (by simp) hp)
      refine no_three G hc' e1 e2 (hrj _ _) (hrj _ _) fun h => ?_
      have := (p i).symm.injective (congrArg Prod.snd h)
      simp at this
  obtain ⟨i, a, b, hpa, hpb, hm⟩ := h1
  have hcov := missing_cover ha hsub hT hpa hpb hm
  obtain ⟨hs, hoa⟩ := split_of_cover hcov
  obtain ⟨-, hob⟩ := split_of_cover fun c => (hcov c).symm
  -- every other label of either pair
  have hB : ∀ b', (p (σ i) b').1 = false →
      ∀ c, G.adj (r, c) (includeV (i, a)) ↔ ¬ G.adj (r, c) (includeV (σ i, b')) := by
    intro b' hb'
    exact (split_of_cover (missing_cover ha hsub hT hpa hb'
      fun e => out_ne (σ i) (hoa _ e))).1
  have hA : ∀ a', (p i a').1 = true →
      (∀ c, G.adj (r, c) (includeV (i, a')) ↔ ¬ G.adj (r, c) (includeV (σ i, b))) ∧
      ∀ y, G.adj (includeV (i, a')) y → y.1 = r := by
    intro a' ha'
    exact split_of_cover (missing_cover ha hsub hT ha' hpb
      fun e => out_ne i (hob _ (G.symm e)))
  refine ⟨i, fun c => G.adj (r, c) (includeV (i, a)), ?_, ?_, ?_⟩
  · intro a' c ha'
    exact ((hA a' ha').1 c).trans (hs c).symm
  · intro b' c hb'
    exact iff_not_comm.mp (hB b' hb' c)
  · intro a' b' ha' _ e
    exact out_ne (σ i) ((hA a' ha').2 _ e)

/-! ## The ring with `r` inserted -/

theorem exists_port : ∀ U : Label → Bool, (Finset.univ.filter fun c => U c = true).card = 2 →
    ∃ q : Label ≃ Bool × Fin 2, ∀ c, (q c).1 = U c := by
  intro U hU
  have h1 : Fintype.card {c // U c = true} = 2 := by rw [Fintype.card_subtype]; exact hU
  have h2 : Fintype.card {c // U c = false} = 2 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Label))
      (fun c => U c = true)
    rw [Fintype.card_subtype]
    simp only [Bool.not_eq_true, Finset.card_univ, Label, Fintype.card_fin] at this hU ⊢
    omega
  let e : ∀ b : Bool, {c // U c = b} ≃ Fin 2 := fun b =>
    match b with
    | true => Fintype.equivFinOfCardEq h1
    | false => Fintype.equivFinOfCardEq h2
  exact ⟨(Equiv.sigmaFiberEquiv U).symm.trans ((Equiv.sigmaCongrRight e).trans
    (Equiv.sigmaEquivProd _ _)), fun c => rfl⟩

theorem two_of_le : ∀ V : Label → Bool, (Finset.univ.filter fun c => V c = true).card ≤ 2 →
    (Finset.univ.filter fun c => (!V c) = true).card ≤ 2 →
    (Finset.univ.filter fun c => V c = true).card = 2 := by
  decide

/-- `r` inserted after `i`. -/
def insPerm (σ : Equiv.Perm ↥(({r} : Finset R)ᶜ)) (i : ↥(({r} : Finset R)ᶜ)) : Equiv.Perm R :=
  Equiv.Perm.ofSubtype σ * Equiv.swap i.val r

theorem insPerm_r (i : ↥(({r} : Finset R)ᶜ)) : insPerm σ i r = (σ i).val := by
  rw [insPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  exact Equiv.Perm.ofSubtype_apply_of_mem σ i.2

theorem insPerm_i (i : ↥(({r} : Finset R)ᶜ)) : insPerm σ i i.val = r := by
  rw [insPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  exact Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simp)

theorem insPerm_out {i j : ↥(({r} : Finset R)ᶜ)} (h : j ≠ i) :
    insPerm σ i j.val = (σ j).val := by
  rw [insPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fun e => h (Subtype.ext e))
    (out_ne j)]
  exact Equiv.Perm.ofSubtype_apply_of_mem σ j.2

theorem insPerm_cyclic (hσ : Cyclic σ) (i : ↥(({r} : Finset R)ᶜ)) : Cyclic (insPerm σ i) := by
  let Rch : R → R → Prop := fun j k => ∃ n : ℕ, (insPerm σ i)^[n] j = k
  have htr : ∀ {a b c}, Rch a b → Rch b c → Rch a c := by
    rintro a b c ⟨n, rfl⟩ ⟨m, rfl⟩
    exact ⟨m + n, Function.iterate_add_apply _ _ _ _⟩
  have h1 : ∀ a, Rch a (insPerm σ i a) := fun a => ⟨1, rfl⟩
  have hir : Rch i.val r := by simpa [insPerm_i] using h1 i.val
  have hri : Rch r (σ i).val := by simpa [insPerm_r] using h1 r
  have hstep : ∀ j, Rch j.val (σ j).val := by
    intro j
    by_cases h : j = i
    · subst h; exact htr hir hri
    · simpa [insPerm_out h] using h1 j.val
  have hout : ∀ j k : ↥(({r} : Finset R)ᶜ), Rch j.val k.val := by
    intro j k
    obtain ⟨n, rfl⟩ := hσ j k
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact htr ih (hstep _)
  intro a b
  show Rch a b
  have hfrom : ∀ k : ↥(({r} : Finset R)ᶜ), Rch a k.val := by
    intro k
    by_cases h : a = r
    · subst h; exact htr hri (hout _ _)
    · exact hout ⟨a, by simpa using h⟩ k
  by_cases h : b = r
  · subst h; exact htr (hfrom i) hir
  · exact hfrom ⟨b, by simpa using h⟩

/-- Reading off the ring. -/
theorem ring_of_link (hσ : Cyclic σ) (ha : RingAdj C σ p)
    (hsub : ∀ x y, G.adj (includeV x) (includeV y) → C.adj x y) (hT : Tight G C)
    {i : ↥(({r} : Finset R)ᶜ)} {U : Label → Prop}
    (hA : ∀ a c, (p i a).1 = true → (G.adj (r, c) (includeV (i, a)) ↔ U c))
    (hB : ∀ b c, (p (σ i) b).1 = false → (G.adj (r, c) (includeV (σ i, b)) ↔ ¬ U c))
    (hAB : ∀ a b, (p i a).1 = true → (p (σ i) b).1 = false →
        ¬ G.adj (includeV (i, a)) (includeV (σ i, b))) : Ring G := by
  have hii := ring_ne ha i
  -- the neighbours of the labels of `r`
  have nU : ∀ c, U c → ∀ v, G.adj (r, c) (includeV v) → v.1 = i ∧ (p i v.2).1 = true := by
    intro c hc v hv
    have e1 := (hA ((p i).symm (true, 0)) c (by simp)).mpr hc
    have e2 := (hA ((p i).symm (true, 1)) c (by simp)).mpr hc
    have hne : (includeV (i, (p i).symm (true, 0)) : Vertex R) ≠
        includeV (i, (p i).symm (true, 1)) := by
      intro h
      have := (p i).symm.injective (congrArg Prod.snd h)
      simp at this
    rcases nbr_cases G e1 e2 hne hv with h | h
    · refine ⟨Subtype.ext (congrArg Prod.fst h), ?_⟩
      have : v.2 = (p i).symm (true, 0) := congrArg Prod.snd h
      rw [this]; simp
    · refine ⟨Subtype.ext (congrArg Prod.fst h), ?_⟩
      have : v.2 = (p i).symm (true, 1) := congrArg Prod.snd h
      rw [this]; simp
  have nV : ∀ c, ¬ U c → ∀ v, G.adj (r, c) (includeV v) →
      v.1 = σ i ∧ (p (σ i) v.2).1 = false := by
    intro c hc v hv
    have e1 := (hB ((p (σ i)).symm (false, 0)) c (by simp)).mpr hc
    have e2 := (hB ((p (σ i)).symm (false, 1)) c (by simp)).mpr hc
    have hne : (includeV (σ i, (p (σ i)).symm (false, 0)) : Vertex R) ≠
        includeV (σ i, (p (σ i)).symm (false, 1)) := by
      intro h
      have := (p (σ i)).symm.injective (congrArg Prod.snd h)
      simp at this
    rcases nbr_cases G e1 e2 hne hv with h | h
    · refine ⟨Subtype.ext (congrArg Prod.fst h), ?_⟩
      have : v.2 = (p (σ i)).symm (false, 0) := congrArg Prod.snd h
      rw [this]; simp
    · refine ⟨Subtype.ext (congrArg Prod.fst h), ?_⟩
      have : v.2 = (p (σ i)).symm (false, 1) := congrArg Prod.snd h
      rw [this]; simp
  -- the split of `r`
  have hcov : ∀ c, G.adj (r, c) (includeV (i, (p i).symm (true, 0))) ∨
      G.adj (r, c) (includeV (σ i, (p (σ i)).symm (false, 0))) := by
    intro c
    by_cases hc : U c
    · exact .inl ((hA _ c (by simp)).mpr hc)
    · exact .inr ((hB _ c (by simp)).mpr hc)
  have hcU : (Finset.univ.filter fun c => decide (¬ U c) = true).card = 2 := by
    have h1 := card_nbrs G (includeV (i, (p i).symm (true, 0))) r
    have h2 := card_nbrs G (includeV (σ i, (p (σ i)).symm (false, 0))) r
    refine two_of_le _ (le_trans (le_of_eq ?_) h2) (le_trans (le_of_eq ?_) h1)
    · congr 1
      ext c
      simp [hB _ c (show (p (σ i) ((p (σ i)).symm (false, 0))).1 = false by simp)]
    · congr 1
      ext c
      simp [hA _ c (show (p i ((p i).symm (true, 0))).1 = true by simp)]
  obtain ⟨q, hq⟩ := exists_port _ hcU
  -- the other links are present
  have hpres : ∀ l a b, l ≠ i → (p l a).1 = true → (p (σ l) b).1 = false →
      G.adj (includeV (l, a)) (includeV (σ l, b)) := by
    intro l a b hl hpa hpb
    by_contra hm
    obtain ⟨c, hc⟩ : ∃ c, U c := by
      by_contra hno
      push Not at hno
      simp [hno] at hcU
    rcases missing_cover ha hsub hT hpa hpb hm c with h | h
    · exact hl (nU c hc _ h).1
    · obtain ⟨h1, h2⟩ := nU c hc _ h
      simp only at h1 h2
      rw [← h1, hpb] at h2
      exact Bool.false_ne_true h2
  let p' : R → (Label ≃ Bool × Fin 2) := fun j =>
    if h : j = r then q else p ⟨j, by simpa using h⟩
  have hpr : p' r = q := by simp [p']
  have hpo : ∀ j : ↥(({r} : Finset R)ᶜ), p' j.val = p j := by
    intro j
    simp [p', out_ne j]
  have hrow : ∀ (c : Label) (k : ↥(({r} : Finset R)ᶜ)) (b : Label),
      G.adj (r, c) (k.val, b) ↔
        (insPerm σ i r = k.val ∧ (p' r c).1 = true ∧ (p' k.val b).1 = false) ∨
        (insPerm σ i k.val = r ∧ (p' k.val b).1 = true ∧ (p' r c).1 = false) := by
    intro c k b
    rw [insPerm_r, hpr, hpo, hq]
    constructor
    · intro e
      by_cases hc : U c
      · obtain ⟨h1, h2⟩ := nU c hc (k, b) e
        simp only at h1 h2
        subst h1
        exact .inr ⟨insPerm_i _, h2, by simp [hc]⟩
      · obtain ⟨h1, h2⟩ := nV c hc (k, b) e
        simp only at h1 h2
        subst h1
        exact .inl ⟨rfl, by simp [hc], h2⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · have hk : σ i = k := Subtype.ext h1
        subst hk
        exact (hB b c h3).mpr (by simpa using h2)
      · have hk : k = i := by
          by_contra hk
          rw [insPerm_out hk] at h1
          exact out_ne _ h1
        subst hk
        exact (hA b c h2).mpr (by simpa using h3)
  refine ⟨insPerm σ i, p', insPerm_cyclic hσ i, ?_⟩
  intro j k a b
  by_cases hj : j = r
  · subst hj
    by_cases hk : k = j
    · subst hk
      constructor
      · intro e; exact (G.cross e rfl).elim
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;>
        · rw [insPerm_r] at h
          exact (out_ne _ h).elim
    · exact hrow a ⟨k, by simpa using hk⟩ b
  · by_cases hk : k = r
    · subst hk
      have := hrow b ⟨j, by simpa using hj⟩ a
      rw [show G.adj (j, a) (k, b) ↔ G.adj (k, b) (j, a) from ⟨G.symm, G.symm⟩, this, or_comm]
    · obtain ⟨j', rfl⟩ : ∃ j' : ↥(({r} : Finset R)ᶜ), j'.val = j := ⟨⟨j, by simpa using hj⟩, rfl⟩
      obtain ⟨k', rfl⟩ : ∃ k' : ↥(({r} : Finset R)ᶜ), k'.val = k := ⟨⟨k, by simpa using hk⟩, rfl⟩
      rw [hpo, hpo]
      have key : ∀ (j k : ↥(({r} : Finset R)ᶜ)) (a b : Label), insPerm σ i j.val = k.val →
          (p j a).1 = true → (p k b).1 = false → G.adj (includeV (j, a)) (includeV (k, b)) := by
        intro j k a b h1 h2 h3
        have hji : j ≠ i := by
          rintro rfl
          rw [insPerm_i] at h1
          exact out_ne k h1.symm
        rw [insPerm_out hji] at h1
        have hk : σ j = k := Subtype.ext h1
        subst hk
        exact hpres j a b hji h2 h3
      have key2 : ∀ (j k : ↥(({r} : Finset R)ᶜ)) (a b : Label),
          G.adj (includeV (j, a)) (includeV (k, b)) → σ j = k → (p j a).1 = true →
          (p k b).1 = false → insPerm σ i j.val = k.val := by
        intro j k a b e h1 h2 h3
        subst h1
        have hji : j ≠ i := by
          rintro rfl
          exact hAB a b h2 h3 e
        rw [insPerm_out hji]
      constructor
      · intro e
        rcases (ha _ _ _ _).mp (hsub (j', a) (k', b) e) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact .inl ⟨key2 _ _ _ _ e h1 h2 h3, h2, h3⟩
        · exact .inr ⟨key2 _ _ _ _ (G.symm e) h1 h2 h3, h2, h3⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact key _ _ _ _ h1 h2 h3
        · exact G.symm (key _ _ _ _ h1 h2 h3)

/-- **One deleted row.** If `G - r` lies in a ring on the other rows and `G` has fewer than
`2 ^ (n + 1) + 2 ^ (n - 5)` independent transversals, then `G` is a ring. -/
theorem ring_of_delete_lt (hσ : Cyclic σ) (ha : RingAdj C σ p) (o : ↥(({r} : Finset R)ᶜ))
    (hsub : ∀ x y, G.adj (includeV x) (includeV y) → C.adj x y)
    (hN : count G < 2 ^ (Fintype.card R + 1) + 2 ^ (Fintype.card R - 5)) : Ring G := by
  have hc := ring_count hσ ha o
  have hcard : Fintype.card ↥(({r} : Finset R)ᶜ) + 1 = Fintype.card R := by
    have h0 : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨r⟩
    rw [Fintype.card_coe, Finset.card_compl, Finset.card_singleton]
    omega
  have hN' : count G < 2 * count C + 2 ^ (Fintype.card R - 5) := by
    rw [hc, hcard]
    rw [pow_succ] at hN
    omega
  have h5 : 2 ^ (Fintype.card R - 5) ≤ count C := by
    rw [hc, hcard]
    exact Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
  have hT : Tight G C := fun c S hS => by
    have := box_le hsub (ring_uniform hσ ha) hS
    omega
  obtain ⟨i, U, h1, h2, h3⟩ := missing_link ha hsub hT (exists_nbr hsub (by omega))
  exact ring_of_link hσ ha hsub hT h1 h2 h3

/-- `ring_of_delete_lt` for a graph that attains the bound. -/
theorem ring_of_delete (hσ : Cyclic σ) (ha : RingAdj C σ p) (o : ↥(({r} : Finset R)ᶜ))
    (hsub : ∀ x y, G.adj (includeV x) (includeV y) → C.adj x y)
    (hN : count G ≤ 2 ^ (Fintype.card R + 1)) : Ring G :=
  ring_of_delete_lt hσ ha o hsub (hN.trans_lt (Nat.lt_add_of_pos_right (by positivity)))

end Equality
end DegreeTwo

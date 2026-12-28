import Ring.Structure
import Ring.Sharp

/-!
# A connected system with equality is a ring

`Tight` systems are those with equality for three rows. If the rows are connected through conflicts,
such a system is one split ring, up to the order of the rows and labels of weight zero.
-/

open Finset

namespace Ring

open ExactRows ExactRows.System

variable {V : Type} [Fintype V] {n : ℕ} (G : System V n)

lemma pos_sum (P : V → Prop) [DecidablePred P] :
    ∑ x : {x // 0 < G.w x}, (if P x.1 then G.w x.1 else 0) = ∑ x, if P x then G.w x else 0 := by
  classical
  rw [← sum_subtype (univ.filter fun x ↦ 0 < G.w x) (by simp) fun x ↦ if P x then G.w x else 0]
  refine sum_filter_of_ne fun x _ h ↦ (G.pos x).lt_of_ne' fun e ↦ h ?_
  rw [e, ite_self]

/-- The labels of positive weight, with the rows renamed by `e`. -/
def relabel (e : Equiv.Perm (Fin n)) : System {x // 0 < G.w x} n where
  row x := e (G.row x.1)
  w x := G.w x.1
  pos x := G.pos x.1
  mass i := by
    rw [← G.mass (e.symm i), pos_sum G fun x ↦ e (G.row x) = i]
    exact sum_congr rfl fun x _ ↦ if_congr (Equiv.apply_eq_iff_eq_symm_apply e) rfl rfl
  edge x y := G.edge x.1 y.1
  sym h := G.sym h
  cross h h' := G.cross h (e.injective h')

/-- One split ring, up to the order of the rows and labels of weight zero. -/
def RingLike [NeZero n] : Prop := ∃ (e : Equiv.Perm (Fin n)) (up : {x // 0 < G.w x} → Bool),
  IsRing (relabel G e) up

/-- Two rows are linked if labels of positive weight in them are in conflict. -/
def Link (i j : Fin n) : Prop :=
  ∃ x y, 0 < G.w x ∧ 0 < G.w y ∧ G.row x = i ∧ G.row y = j ∧ G.edge x y

/-- No proper part of the rows is closed under links. -/
def Connected : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → (∀ i ∈ A, ∀ j, Link G i j → j ∈ A) → A = univ

variable {G}

lemma link_iff {i j : Fin n} : Link G i j ↔ (U G i j).Nonempty := by
  constructor
  · rintro ⟨x, y, hx, hy, h1, h2, h3⟩
    exact ⟨x, mem_U.mpr ⟨h1, hx, y, hy, h2, h3⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨h1, hx, y, hy, h2, h3⟩ := mem_U.mp hx
    exact ⟨x, y, hx, hy, h1, h2, h3⟩

lemma Link.symm {i j : Fin n} (h : Link G i j) : Link G j i := by
  obtain ⟨x, y, hx, hy, h1, h2, h3⟩ := h
  exact ⟨y, x, hy, hx, h2, h1, G.sym h3⟩

lemma U_unique (h : Tight G) {i j k : Fin n} {x : V} (h1 : x ∈ U G i j) (h2 : x ∈ U G i k) :
    j = k := by
  obtain ⟨-, h3, z, hz, h4, h5⟩ := mem_U.mp h1
  obtain ⟨-, -, z', hz', h4', h5'⟩ := mem_U.mp h2
  rw [← h4, ← h4', h.2 x z z' h3 hz hz' h5 h5']

/-- With two linked rows, both links have mass one and there are no other labels. -/
lemma two_links (h : Tight G) {i j k : Fin n} (hjk : j ≠ k) (h1 : Link G i j) (h2 : Link G i k) :
    ∑ x ∈ U G i j, G.w x = 1 ∧ ∀ x, 0 < G.w x → G.row x = i → x ∈ U G i j ∨ x ∈ U G i k := by
  classical
  have hU (i j : Fin n) : U G i j ⊆ univ.filter (G.row · = i) := fun x hx ↦ by
    simpa using (mem_U.mp hx).1
  have m1 := one_le h (link_iff.mp h1)
  have m2 := one_le h (link_iff.mp h2)
  have hd : Disjoint (U G i j) (U G i k) :=
    disjoint_left.mpr fun x hx hx' ↦ hjk (U_unique h hx hx')
  have m3 := sum_union hd (f := G.w)
  have m4 := sum_le_sum_of_subset_of_nonneg (union_subset (hU i j) (hU i k)) fun x _ _ ↦ G.pos x
  rw [sum_row] at m4
  refine ⟨by linarith, fun x hx hr ↦ ?_⟩
  by_contra h0
  have := sum_lt_sum_of_subset (union_subset (hU i j) (hU i k)) (by simpa using hr)
    (by simpa using h0) hx fun x _ _ ↦ G.pos x
  rw [sum_row] at this
  linarith

lemma link_cases (h : Tight G) {i j k l : Fin n} (hjk : j ≠ k) (h1 : Link G i j) (h2 : Link G i k)
    (h3 : Link G i l) : l = j ∨ l = k := by
  obtain ⟨x, hx⟩ := link_iff.mp h3
  obtain ⟨hr, hx0, -⟩ := mem_U.mp hx
  exact ((two_links h hjk h1 h2).2 x hx0 hr).imp (U_unique h hx) (U_unique h hx)

lemma edge_of (h : Tight G) {i j : Fin n} (h1 : ∑ x ∈ U G i j, G.w x = 1) {x y : V}
    (hx : x ∈ U G i j) (hy : y ∈ U G j i) : G.edge x y := by
  classical
  by_contra e
  have h2 := sum_U h hx
  have h3 : ∑ y ∈ U G j i, (if G.edge x y then G.w y else 0) < ∑ y ∈ U G j i, G.w y := by
    refine sum_lt_sum (fun y _ ↦ ?_) ⟨y, hy, ?_⟩
    · split_ifs
      exacts [le_rfl, G.pos y]
    · rw [ite_eq_right e]
      exact (mem_U.mp hy).2.1
  rw [mass_symm h, h1] at h3
  exact h3.ne (by convert h2)

lemma Half.link {i j : Fin n} (h : Half G i j) : Link G i j := by
  obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := h
  have key (A : Finset V) (hA : ∑ x ∈ A, G.w x = 1) : ∃ x ∈ A, 0 < G.w x := by
    by_contra! h0
    rw [sum_eq_zero fun z hz ↦ le_antisymm (h0 z hz) (G.pos z)] at hA
    norm_num at hA
  obtain ⟨x, hx, hx0⟩ := key A h3
  obtain ⟨y, hy, hy0⟩ := key B h4
  exact ⟨x, y, hx0, hy0, h1 x hx, h2 y hy, h5 x hx y hy⟩

/-- In a connected system with at least three rows, every linked row has a second one. -/
lemma exists_other (h : Tight G) (hn : 3 ≤ n) (hc : Connected G) (i j : Fin n) :
    ∃ k, k ≠ j ∧ Link G i k := by
  classical
  rcases h.split i with ⟨k, h1, h2⟩ | ⟨k, l, hkl, h1, h2⟩
  · exfalso
    have hA : ({i, k} : Finset (Fin n)) = univ := by
      refine hc _ (insert_nonempty _ _) fun a ha b hab ↦ ?_
      obtain ⟨x, y, hx, hy, rfl, rfl, e⟩ := hab
      rw [mem_insert, mem_singleton] at ha ⊢
      exact (h2 x hx ha).2 y hy e
    have := congrArg card hA
    rw [card_univ, Fintype.card_fin] at this
    have := card_le_two (a := i) (b := k)
    omega
  · by_cases hk : k = j
    · exact ⟨l, fun e ↦ hkl (hk.trans e.symm), h2.link⟩
    · exact ⟨k, hk, h1.link⟩

/-- The rows of a connected system in the order of the ring. -/
lemma exists_order [NeZero n] (h : Tight G) (hn : 3 ≤ n) (hc : Connected G) :
    ∃ g : Equiv.Perm (Fin n), ∀ i, Link G (g i) (g (i + 1)) := by
  classical
  choose o ho1 ho2 using exists_other h hn hc
  let s : ℕ → Fin n × Fin n := fun m ↦ (fun a ↦ (a.2, o a.2 a.1))^[m] (0, o 0 0)
  let f : ℕ → Fin n := fun m ↦ (s m).1
  have hs (m : ℕ) : s (m + 1) = ((s m).2, o (s m).2 (s m).1) := Function.iterate_succ_apply' _ _ _
  have f1 (m : ℕ) : f (m + 1) = (s m).2 := by simp only [f, hs]
  have f2 (m : ℕ) : f (m + 2) = o (f (m + 1)) (f m) := by rw [f1, hs, f1]
  have l1 (m : ℕ) : Link G (f m) (f (m + 1)) := by
    cases m with
    | zero => exact ho2 0 0
    | succ m => rw [f2]; exact ho2 _ _
  have ne2 (m : ℕ) : f (m + 2) ≠ f m := by rw [f2]; exact ho1 _ _
  have ne1 (m : ℕ) : f (m + 1) ≠ f m := by
    obtain ⟨x, y, -, -, h1, h2, h3⟩ := l1 m
    rw [← h1, ← h2]
    exact (G.cross h3).symm
  have hex : ∃ m, ∃ j < m, f j = f m := by
    obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases hab.lt_or_gt with hab | hab
    · exact ⟨b, a, hab, e⟩
    · exact ⟨a, b, hab, e.symm⟩
  obtain ⟨j, hj, e⟩ := Nat.find_spec hex
  have hmin (b : ℕ) (hb : b < Nat.find hex) (a : ℕ) (hab : a < b) : f a ≠ f b := fun e ↦
    Nat.find_min hex hb ⟨a, hab, e⟩
  generalize Nat.find hex = m at *
  have h3 : 3 ≤ m := by
    by_contra! h0
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (m = 1 ∧ j = 0) ∨ (m = 2 ∧ j = 0) ∨ (m = 2 ∧ j = 1) := by omega
    · exact ne1 0 e.symm
    · exact ne2 0 e.symm
    · exact ne1 1 e.symm
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  have hinj : Set.InjOn f (range (p + 1) : Set ℕ) := by
    intro a ha b hb e
    rw [mem_coe, mem_range] at ha hb
    rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd e (hmin b hb a hab)
    · exact hab
    · exact absurd e.symm (hmin a ha b hab)
  have back : Link G (f j) (f p) := by rw [e]; exact (l1 p).symm
  obtain rfl : j = 0 := by
    by_contra h0
    obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
    rcases link_cases h (ne2 q).symm (l1 q).symm (l1 (q + 1)) back with h1 | h1
    · have := hinj (by simp) (by simp; omega) h1
      omega
    · by_cases hq : q + 2 = p + 1
      · rw [hq] at h1; exact ne1 p h1.symm
      · have := hinj (by simp) (by simp; omega) h1
        subst this
        exact ne2 (q + 1) e.symm
  have hall : (range (p + 1)).image f = univ := by
    refine hc _ ⟨f 0, mem_image_of_mem f (by simp)⟩ fun a ha b hab ↦ ?_
    obtain ⟨c, hcm, rfl⟩ := mem_image.mp ha
    rw [mem_range] at hcm
    cases c with
    | zero =>
      have : f 1 ≠ f p := hmin p (by omega) 1 (by omega)
      rcases link_cases h this (l1 0) back hab with rfl | rfl
      · exact mem_image_of_mem f (by simp; omega)
      · exact mem_image_of_mem f (by simp)
    | succ c =>
      rcases link_cases h (ne2 c).symm (l1 c).symm (l1 (c + 1)) hab with rfl | rfl
      · exact mem_image_of_mem f (by simp; omega)
      · by_cases hq : c + 2 = p + 1
        · rw [show c + 1 + 1 = p + 1 from hq, ← e]
          exact mem_image_of_mem f (by simp)
        · exact mem_image_of_mem f (by simp; omega)
  have hpn : p + 1 = n := by
    have := card_image_of_injOn hinj
    rwa [hall, card_univ, Fintype.card_fin, card_range, eq_comm] at this
  subst hpn
  have ginj : Function.Injective fun i : Fin (p + 1) ↦ f i.val := fun a b e ↦
    Fin.ext (hinj (by simp; omega) (by simp; omega) e)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp ginj), fun i ↦ ?_⟩
  change Link G (f i.val) (f (i + 1).val)
  rw [val_succ (by omega)]
  split_ifs with hi
  · have e' : f (i.val + 1) = f 0 := by rw [hi]; exact e.symm
    rw [← e']; exact l1 _
  · exact l1 _

/-- **A connected system with equality for three rows is a split ring.** -/
theorem ringLike_of_connected [NeZero n] (h : Tight G) (hn : 3 ≤ n) (hc : Connected G) :
    RingLike G := by
  classical
  obtain ⟨g, hg⟩ := exists_order h hn hc
  have ne2 (i : Fin n) : i + 1 + 1 ≠ i := by
    rw [Ne, Fin.ext_iff, val_succ (by omega), val_succ (by omega)]
    split_ifs <;> omega
  have back (i : Fin n) : Link G (g (i + 1)) (g i) := (hg i).symm
  have gne (i : Fin n) : g (i + 1 + 1) ≠ g i := fun e ↦ ne2 i (g.injective e)
  have pred (i : Fin n) : ∃ p, p + 1 = i := ⟨i - 1, sub_add_cancel _ _⟩
  have m1 (i : Fin n) : ∑ x ∈ U G (g i) (g (i + 1)), G.w x = 1 := by
    obtain ⟨p, rfl⟩ := pred i
    exact (two_links h (gne p) (hg _) (back p)).1
  have cover (i : Fin n) (x : V) (hx : 0 < G.w x) (hr : G.row x = g (i + 1)) :
      x ∈ U G (g (i + 1)) (g (i + 1 + 1)) ∨ x ∈ U G (g (i + 1)) (g i) :=
    (two_links h (gne i) (hg _) (back i)).2 x hx hr
  let up : {x // 0 < G.w x} → Bool := fun x ↦
    decide (x.1 ∈ U G (G.row x.1) (g (g.symm (G.row x.1) + 1)))
  have upt (x : {x // 0 < G.w x}) (i : Fin n) (hr : G.row x.1 = g i) :
      up x = true ↔ x.1 ∈ U G (g i) (g (i + 1)) := by
    simp only [up, decide_eq_true_eq, hr, Equiv.symm_apply_apply]
  have upf (x : {x // 0 < G.w x}) (i : Fin n) (hr : G.row x.1 = g (i + 1)) :
      up x = false ↔ x.1 ∈ U G (g (i + 1)) (g i) := by
    rw [← Bool.not_eq_true, upt x _ hr]
    constructor
    · exact fun h1 ↦ (cover i x.1 x.2 hr).resolve_left h1
    · exact fun h1 h2 ↦ gne i (U_unique h h2 h1)
  refine ⟨g.symm, up, ?_, ?_⟩
  · have half (i : Fin n) : ∑ x : V, (if g.symm (G.row x) = i ∧
        decide (x ∈ U G (G.row x) (g (g.symm (G.row x) + 1))) = true then G.w x else 0) = 1 := by
      rw [← m1 i, ← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext x
      rw [mem_filter, and_iff_right (mem_univ x), decide_eq_true_eq]
      constructor
      · rintro ⟨rfl, hx⟩
        rwa [Equiv.apply_symm_apply]
      · intro hx
        have hr := (mem_U.mp hx).1
        rw [hr, Equiv.symm_apply_apply]
        exact ⟨rfl, hx⟩
    intro i b
    refine (pos_sum G fun x ↦ g.symm (G.row x) = i ∧
      decide (x ∈ U G (G.row x) (g (g.symm (G.row x) + 1))) = b).trans ?_
    cases b with
    | true => exact half i
    | false =>
      have h2 := G.mass (g i)
      have h3 : ∀ x : V, (if G.row x = g i then G.w x else 0) =
          (if g.symm (G.row x) = i ∧
            decide (x ∈ U G (G.row x) (g (g.symm (G.row x) + 1))) = true then G.w x else 0) +
          if g.symm (G.row x) = i ∧
            decide (x ∈ U G (G.row x) (g (g.symm (G.row x) + 1))) = false then G.w x else 0 := by
        intro x
        rw [if_congr (Equiv.symm_apply_eq g).symm rfl rfl]
        by_cases h4 : g.symm (G.row x) = i
        · cases decide (x ∈ U G (G.row x) (g (g.symm (G.row x) + 1))) <;> simp [h4]
        · simp [h4]
      rw [sum_congr rfl fun x _ ↦ h3 x, sum_add_distrib, half i] at h2
      linarith
  · intro x y
    have hx : G.row x.1 = g (g.symm (G.row x.1)) := (g.apply_symm_apply _).symm
    have hy : G.row y.1 = g (g.symm (G.row y.1)) := (g.apply_symm_apply _).symm
    change G.edge x.1 y.1 ↔ (up x = true ∧ up y = false ∧ g.symm (G.row y.1) = g.symm (G.row x.1) + 1) ∨
      (up y = true ∧ up x = false ∧ g.symm (G.row x.1) = g.symm (G.row y.1) + 1)
    generalize g.symm (G.row x.1) = i at *
    generalize g.symm (G.row y.1) = j at *
    have fwd (x y : {x // 0 < G.w x}) (i : Fin n) (hx : G.row x.1 = g i)
        (hy : G.row y.1 = g (i + 1)) : G.edge x.1 y.1 ↔ up x = true ∧ up y = false := by
      rw [upt x i hx, upf y i hy]
      constructor
      · intro e
        exact ⟨mem_U.mpr ⟨hx, x.2, y.1, y.2, hy, e⟩, mem_U.mpr ⟨hy, y.2, x.1, x.2, hx, G.sym e⟩⟩
      · exact fun e ↦ edge_of h (m1 i) e.1 e.2
    constructor
    · intro e
      obtain ⟨p, rfl⟩ := pred i
      have hl : Link G (g (p + 1)) (g j) := ⟨x.1, y.1, x.2, y.2, hx, hy, e⟩
      rcases link_cases h (gne p) (hg _) (back p) hl with h1 | h1
      · obtain rfl := g.injective h1
        exact .inl ⟨((fwd x y _ hx hy).mp e).1, ((fwd x y _ hx hy).mp e).2, rfl⟩
      · obtain rfl := g.injective h1
        have := (fwd y x _ hy hx).mp (G.sym e)
        exact .inr ⟨this.1, this.2, rfl⟩
    · rintro (⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩)
      · exact (fwd x y _ hx hy).mpr ⟨h1, h2⟩
      · exact G.sym ((fwd y x _ hy hx).mpr ⟨h1, h2⟩)

/-! ### Values -/

/-- Labels of weight zero and the names of the rows do not matter for the values. -/
lemma T_relabel [DecidableEq V] (e : Equiv.Perm (Fin n)) (k : ℕ) : (relabel G e).T k = G.T k := by
  classical
  let ι : {x // 0 < G.w x} ↪ V := Function.Embedding.subtype _
  have ok (x y : {x // 0 < G.w x}) : (relabel G e).ok x y ↔ G.ok x.1 y.1 :=
    and_congr (not_congr e.injective.eq_iff) Iff.rfl
  have mem (s : Finset {x // 0 < G.w x}) : s ∈ (relabel G e).sets k ↔ s.map ι ∈ G.sets k := by
    rw [memS, memS, card_map, coe_map, Set.InjOn.pairwise_image ι.injective.injOn]
    exact and_congr Iff.rfl (forall₅_congr fun x _ y _ _ ↦ ok x y)
  rw [System.T, System.T]
  refine sum_of_injOn (fun s ↦ s.map ι) (fun _ _ _ _ h ↦ map_injective ι h)
    (fun s hs ↦ (mem s).mp hs) ?_ fun s _ ↦ (prod_map s ι G.w).symm
  intro s hs h0
  by_contra hp
  have hpos : ∀ x ∈ s, 0 < G.w x := fun x hx ↦
    (G.pos x).lt_of_ne' fun e ↦ hp (prod_eq_zero hx e)
  have hm : (s.subtype fun x ↦ 0 < G.w x).map ι = s := subtype_map_of_mem hpos
  exact h0 ⟨_, (mem _).mpr (hm.symm ▸ hs), hm⟩

/-- The values of a ring. -/
theorem RingLike.T_eq [NeZero n] [DecidableEq V] (h : RingLike G) {k : ℕ} (hk : k ≤ n) :
    G.T k = ringValue n k := by
  classical
  obtain ⟨e, up, h⟩ := h
  rw [← T_relabel e, Ring.T_eq h hk]

lemma load_relabel (e : Equiv.Perm (Fin n)) (x : {x // 0 < G.w x}) :
    (relabel G e).load x = G.load x.1 := by
  classical
  have := pos_sum G fun y ↦ G.edge x.1 y
  rw [System.load, System.load]
  exact (sum_congr rfl fun y _ ↦ if_congr Iff.rfl rfl rfl).trans this

end Ring

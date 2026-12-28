import CacSys

/-!
# Systems whose row graph is a cactus have rooted laws, if cycles and links have them
-/

namespace Cactus
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- the row graph of the rows `B` -/
def RG (G : SimpleGraph (I × L)) (B : Finset I) : SimpleGraph I where
  Adj i j := i ∈ B ∧ j ∈ B ∧ i ≠ j ∧ ∃ a b, G.Adj (i, a) (j, b)
  symm := ⟨fun _ _ ⟨h1, h2, h, a, b, hab⟩ => ⟨h2, h1, h.symm, b, a, hab.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

omit [Fintype I] [DecidableEq I] in
lemma RG.mono (G : SimpleGraph (I × L)) {B B' : Finset I} (h : B' ⊆ B) : RG G B' ≤ RG G B :=
  fun _ _ ⟨h1, h2, h3⟩ => ⟨h h1, h h2, h3⟩

omit [Fintype I] [DecidableEq I] in
lemma cf_true {G : SimpleGraph (I × L)} {i j : I} {a b : L} (h : cf G i j a b = true) :
    G.Adj (i, a) (j, b) := by unfold cf at h; simpa using h

omit [Fintype I] in
lemma two_le (G : SimpleGraph (I × L)) {B : Finset I} {i j j' : I} (a : L) (hj : j ∈ B) (hj' : j' ∈ B)
    (ne : j ≠ j') : dout (cf G i j) a + dout (cf G i j') a ≤ dg G B i a := by
  have := sum_pair (f := fun j => dout (cf G i j) a) ne
  rw [← this]
  refine sum_le_sum_of_subset (insert_subset hj (singleton_subset_iff.2 hj'))

omit [Fintype I] [DecidableEq I] in
lemma one_le (G : SimpleGraph (I × L)) {B : Finset I} {i j : I} (a : L) (hj : j ∈ B) :
    dout (cf G i j) a ≤ dg G B i a :=
  single_le_sum (f := fun j => dout (cf G i j) a) (fun _ _ => Nat.zero_le _) hj

lemma mem_edges_getVert {V : Type*} {T : SimpleGraph V} {u v x y : V} (p : T.Walk u v)
    (h : s(x, y) ∈ p.edges) : ∃ k < p.length, (x = p.getVert k ∧ y = p.getVert (k + 1)) ∨
      (y = p.getVert k ∧ x = p.getVert (k + 1)) := by
  rw [← SimpleGraph.Walk.mem_edges_toSubgraph, SimpleGraph.Subgraph.mem_edgeSet,
    SimpleGraph.Walk.toSubgraph_adj_iff] at h
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨k, h2, ?_⟩
  rcases Sym2.eq_iff.1 h1 with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨h.symm, h'.symm⟩
  · exact Or.inr ⟨h.symm, h'.symm⟩

/-- the rows of a cycle -/
lemma RL.of_cycle (cyc : ∀ n, 1 ≤ n → ∀ H, V n H → RC n H) {G : SimpleGraph (I × L)} (S : Sys G)
    {B : Finset I} {c : I} (cB : c ∈ B) {C : (RG G B).Walk c c} (hC : C.IsCycle)
    (hs : ∀ x ∈ B, x ∈ C.support) (he : ∀ x y, (RG G B).Adj x y → s(x, y) ∈ C.edges) :
    ∃ (n : ℕ) (r : Fin n → I), En r (B.erase c) ∧ RL G r (B.erase c) c := by
  obtain ⟨n, hn⟩ : ∃ n, C.length = n + 1 := ⟨C.length - 1, by have := hC.three_le_length; omega⟩
  have n2 : 2 ≤ n := by have := hC.three_le_length; omega
  set g : ℕ → I := C.getVert with hg
  have g0 : g 0 = c := C.getVert_zero
  have gn : g (n + 1) = c := by rw [← hn]; exact C.getVert_length
  have inj : ∀ {i j : ℕ}, 1 ≤ i → i ≤ n + 1 → 1 ≤ j → j ≤ n + 1 → g i = g j → i = j :=
    fun h1 h2 h3 h4 h => hC.getVert_injOn ⟨h1, by omega⟩ ⟨h3, by omega⟩ h
  have adj : ∀ i ≤ n, (RG G B).Adj (g i) (g (i + 1)) := fun i hi => C.adj_getVert_succ (by omega)
  have gB : ∀ i ≤ n + 1, g i ∈ B := fun i hi => by
    rcases hi.eq_or_lt with rfl | hi
    · rw [gn]; exact cB
    · exact (adj i (by omega)).1
  have ed : ∀ x y a b, x ∈ B → y ∈ B → x ≠ y → cf G x y a b = true → ∃ k ≤ n,
      (x = g k ∧ y = g (k + 1)) ∨ (y = g k ∧ x = g (k + 1)) := fun x y a b hx hy ne h => by
    obtain ⟨k, h1, h2⟩ := mem_edges_getVert C (he x y ⟨hx, hy, ne, a, b, cf_true h⟩)
    exact ⟨k, by omega, h2⟩
  have F : ∀ {x : Bool}, (x = true → False) → x = false := by decide
  set r : Fin n → I := fun j => g (j + 1) with hr
  have rA : ∀ j, r j ∈ B.erase c := fun j => mem_erase.2 ⟨fun h => by
    have := inj (by omega) (by omega) (by omega) le_rfl (h.trans gn.symm); omega, gB _ (by omega)⟩
  have en : En r (B.erase c) := by
    refine ⟨fun i j h => Fin.ext ?_, rA, fun i hi => ?_⟩
    · have := inj (by omega) (by omega) (by omega) (by omega) h; omega
    · rw [mem_erase] at hi
      obtain ⟨k, h1, h2⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (hs i hi.2)
      have k0 : k ≠ 0 := by rintro rfl; exact hi.1 (h1 ▸ g0)
      have k1 : k ≠ n + 1 := by rintro rfl; exact hi.1 (h1 ▸ gn)
      refine ⟨⟨k - 1, by omega⟩, ?_⟩
      simp only [hr]
      rw [Nat.sub_add_cancel (by omega)]; exact h1
  set H : ℕ → Lk := fun t => cf G (g t) (g (t + 1)) with hH
  have dn : ∀ t x, din (H t) x = dout (cf G (g (t + 1)) (g t)) x := fun t x => din_cf G _ _ x
  have ne2 : ∀ t < n, g t ≠ g (t + 2) := fun t ht h => by
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · rw [g0, ← gn] at h
      have := inj (by omega) le_rfl (by omega) (by omega) h; omega
    · have := inj t0 (by omega) (by omega) (by omega) h; omega
  have ne1 : g 1 ≠ g n := fun h => by have := inj le_rfl (by omega) (by omega) (by omega) h; omega
  have hV : V n H := by
    refine ⟨fun i hi => ?_, fun i hi x => ?_, fun a => ?_⟩
    · obtain ⟨-, -, -, a, b, h⟩ := adj i hi
      exact ⟨a, b, by simp [hH, cf, h]⟩
    · rw [dn]
      exact (two_le G x (mem_univ _) (mem_univ _) (ne2 i hi)).trans (S.deg _ x)
    · rw [dn, gn]
      simp only [hH, g0]
      exact (two_le G a (mem_univ _) (mem_univ _) ne1).trans (S.deg c a)
  refine ⟨n, r, en, RL.of_RC (by omega) en (notMem_erase c B) (cyc n (by omega) H hV)
    (fun j hj a b h => ?_) (fun j hj a b h => Or.inl ?_) (fun i j hj a b h => ?_) S.rows
    (fun j h0 h1 a b => F fun h => ?_) (fun i j hij a b => F fun h => ?_) (fun j a ha => ?_)
    (fun a ha => ?_)⟩
  · simp only [hH, g0]
    simpa only [hr, hj] using h
  · simp only [hH, gn]
    simpa only [hr, hj] using h
  · simp only [hH]
    simpa only [hr, hj] using h
  · obtain ⟨k, hk, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := ed _ _ a b cB (gB _ (by omega)) (mem_erase.1 (rA j)).1.symm h
    · rcases Nat.eq_zero_or_pos k with rfl | k0
      · have := inj (by omega) (by omega) (by omega) (by omega) h3; omega
      · have := inj (by omega) (by omega) (by omega) (by omega) (gn.trans h2); omega
    · have := inj (by omega) (by omega) (by omega) (by omega) (gn.trans h3)
      have := inj (by omega) (by omega) (by omega) (by omega) h2; omega
  · obtain ⟨k, hk, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := ed _ _ a b (gB _ (by omega)) (gB _ (by omega))
      (fun h => by have := inj (by omega) (by omega) (by omega) (by omega) h; omega) h
    · have := inj (by omega) (by omega) (by omega) (by omega) h3
      have := inj (by omega) (by omega) (by omega) (by omega) h2; omega
    · have := inj (by omega) (by omega) (by omega) (by omega) h3
      rcases Nat.eq_zero_or_pos k with rfl | k0
      · rw [g0, ← gn] at h2
        have := inj (by omega) (by omega) (by omega) (by omega) h2; omega
      · have := inj (by omega) (by omega) (by omega) (by omega) h2; omega
  · rw [insert_erase cB, mem_hosts] at ha
    rw [mem_hst_iff]
    unfold ps
    rw [Nat.add_sub_cancel, dn]
    have h1 := one_le G (i := r j) a (gB j (by omega))
    have h2 := one_le G (i := r j) a (gB (j + 1 + 1) (by omega))
    rw [ha] at h1 h2
    exact ⟨Nat.le_zero.1 h1, Nat.le_zero.1 h2⟩
  · rw [mem_Dr, dn, gn] at ha
    rw [mem_Dt]
    simp only [hH, g0] at ha
    refine ha.trans (two_le G a ?_ ?_ ne1)
    · exact rA ⟨0, by omega⟩
    · have := rA ⟨n - 1, by omega⟩
      simp only [hr] at this
      rwa [Nat.sub_add_cancel (by omega)] at this

/-- two rows -/
lemma RL.of_link (lin : ∀ K : Lk, (∀ a, dout K a ≤ 2) → (∀ b, din K b ≤ 2) →
    (∃ a b, K a b = true) → RC 1 (lnk K)) {G : SimpleGraph (I × L)} (S : Sys G) {c v : I}
    (hv : v ≠ c) : RL G (fun _ : Fin 1 => v) {v} c := by
  have en : En (fun _ : Fin 1 => v) ({v} : Finset I) :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => mem_singleton_self v, fun i hi =>
      ⟨0, (mem_singleton.1 hi).symm⟩⟩
  have R : RC 1 (lnk (cf G c v)) := by
    by_cases h : ∃ a b, cf G c v a b = true
    · exact lin _ (fun a => (one_le G a (mem_univ v)).trans (S.deg c a))
        (fun b => by rw [din_cf]; exact (one_le G b (mem_univ c)).trans (S.deg v b)) h
    · have : cf G c v = fun _ _ => false := by
        funext a b
        by_contra h'
        exact h ⟨a, b, by simpa using h'⟩
      rw [this]; exact RC.empty
  have e1 : ∀ a, dout (lnk (cf G c v) 1) a = 0 := fun a => by simp [lnk, dout]
  have e2 : ∀ a, din (lnk (cf G c v) 1) a = 0 := fun a => by simp [lnk, din]
  refine RL.of_RC le_rfl en (by simpa using hv.symm) R (fun j _ a b h => h) (fun j _ a b h =>
    Or.inr ⟨rfl, by rw [cf_symm] at h; exact h⟩) (fun i j hj => by omega) S.rows
    (fun j hj => by omega) (fun i j hj => by omega) (fun j a ha => ?_) (fun a ha => ?_)
  · have : ps 1 j = 1 := by unfold ps; omega
    rw [mem_hst_iff, this, e1]
    rw [mem_hosts] at ha
    have h1 := one_le G (i := v) a (mem_insert_self c {v})
    rw [ha] at h1
    exact ⟨by change din (cf G c v) a = 0; rw [din_cf]; exact Nat.le_zero.1 h1, rfl⟩
  · rw [mem_Dr, e2, add_zero] at ha
    rw [mem_Dt]
    exact ha.trans (one_le G a (mem_singleton_self v))

lemma en_sub (A : Finset I) : En (fun j : {i // i ∈ A} => j.1) A :=
  ⟨Subtype.val_injective, fun j => j.2, fun i hi => ⟨⟨i, hi⟩, rfl⟩⟩

omit [Fintype I] in
lemma en_sum {J T : Type*} {r₁ : J → I} {r₂ : T → I} {A₁ A₂ : Finset I} (e₁ : En r₁ A₁)
    (e₂ : En r₂ A₂) (hd : Disjoint A₁ A₂) : En (Sum.elim r₁ r₂) (A₁ ∪ A₂) := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · refine Sum.elim_injective.2 ⟨e₁.inj, e₂.inj, fun j t h => ?_⟩
    exact disjoint_left.1 hd (e₁.mem j) (h ▸ e₂.mem t)
  · rintro (j | t)
    · exact mem_union_left _ (e₁.mem j)
    · exact mem_union_right _ (e₂.mem t)
  · rcases mem_union.1 hi with hi | hi
    · obtain ⟨j, hj⟩ := e₁.surj i hi; exact ⟨.inl j, hj⟩
    · obtain ⟨j, hj⟩ := e₂.surj i hi; exact ⟨.inr j, hj⟩

omit [Fintype I] in
lemma en_one (v : I) : En (fun _ : Unit => v) ({v} : Finset I) :=
  ⟨fun _ _ _ => rfl, fun _ => mem_singleton_self v, fun i hi => ⟨(), (mem_singleton.1 hi).symm⟩⟩

/-- **All cacti have laws rooted at any of their rows.** -/
theorem cactus_rooted (cyc : ∀ n, 1 ≤ n → ∀ H, V n H → RC n H)
    (lin : ∀ K : Lk, (∀ a, dout K a ≤ 2) → (∀ b, din K b ≤ 2) → (∃ a b, K a b = true) → RC 1 (lnk K))
    {G : SimpleGraph (I × L)} (S : Sys G) : ∀ (n : ℕ) (B : Finset I), B.card = n → ∀ c ∈ B,
      IsCactus (RG G B) → RL G (fun j : {i // i ∈ B.erase c} => j.1) (B.erase c) c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro B hn c cB hc
  have hAc : (B.erase c).card = n - 1 := by rw [card_erase_of_mem cB, hn]
  have n1 : 1 ≤ n := by rw [← hn]; exact card_pos.2 ⟨c, cB⟩
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | n3
  · -- one row
    have h0 : B.erase c = ∅ := card_eq_zero.1 hAc
    have := RL.move (r := (Empty.elim : Empty → I)) ⟨fun a => a.elim, fun a => a.elim, fun i hi => by
      rw [h0] at hi; simp at hi⟩ (en_sub (B.erase c)) (h0 ▸ RL.nil G _ c)
    exact this
  · -- two rows
    obtain ⟨v, hv⟩ := card_eq_one.1 hAc
    have hvc : v ≠ c := (mem_erase.1 (hv ▸ mem_singleton_self v)).1
    refine RL.move (r := fun _ : Fin 1 => v) ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => hv ▸ mem_singleton_self v, fun i hi => ⟨0, ?_⟩⟩ (en_sub _) (hv ▸ RL.of_link lin S hvc)
    rw [hv] at hi; exact (mem_singleton.1 hi).symm
  -- three or more rows
  rcases cactus_cases (T := RG G B) (fun u v h => ⟨h.1, h.2.1⟩) (hn ▸ n3) hc cB with ⟨v, Z, hZ⟩ | ⟨C, h1, h2, h3⟩
  swap
  · obtain ⟨m, r, e, h⟩ := RL.of_cycle cyc S cB h1 h2 h3
    exact RL.move e (en_sub _) h
  classical
  obtain ⟨vB, ZB, ⟨z, hz⟩, vZ, ⟨w, wB, wZ, wv⟩, hadj⟩ := hZ
  -- the statement for smaller sets
  have sm : ∀ B' ⊆ B, B' ≠ B → ∀ c' ∈ B', RL G (fun j : {i // i ∈ B'.erase c'} => j.1) (B'.erase c') c' :=
    fun B' h1 h2 c' hc' => IH _ (hn ▸ card_lt_card (h1.ssubset_of_ne h2)) B' rfl c' hc'
      (hc.anti (RG.mono G h1))
  by_cases hvc : v = c
  · -- two systems with the same root
    subst hvc
    set A₁ := {i ∈ B | i ∈ Z} with hA₁
    set A₂ := {i ∈ B | i ∉ Z ∧ i ≠ v} with hA₂
    have hd : Disjoint A₁ A₂ := by
      rw [disjoint_left]; intro i h1 h2; exact (mem_filter.1 h2).2.1 (mem_filter.1 h1).2
    have hU : A₁ ∪ A₂ = B.erase v := by
      ext i
      simp only [hA₁, hA₂, mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨fun h => vZ (h ▸ h2), h1⟩
        · exact ⟨h3, h1⟩
      · rintro ⟨h1, h2⟩
        by_cases h : i ∈ Z
        · exact Or.inl ⟨h2, h⟩
        · exact Or.inr ⟨h2, h, h1⟩
    have v1 : v ∉ A₁ := fun h => vZ (mem_filter.1 h).2
    have v2 : v ∉ A₂ := fun h => (mem_filter.1 h).2.2 rfl
    have R₁ := sm (insert v A₁) (insert_subset vB (filter_subset _ _)) (fun h => by
      rw [← h, mem_insert] at wB
      exact wB.elim wv fun h => wZ (mem_filter.1 h).2) v (mem_insert_self _ _)
    have R₂ := sm (insert v A₂) (insert_subset vB (filter_subset _ _)) (fun h => by
      have := ZB hz
      rw [← h, mem_coe, mem_insert] at this
      exact this.elim (fun h => vZ (h ▸ hz)) fun h => (mem_filter.1 h).2.1 hz) v (mem_insert_self _ _)
    rw [erase_insert v1] at R₁
    rw [erase_insert v2] at R₂
    have := RL.same S (en_sub A₁) (en_sub A₂) hd (fun i hi j hj a b hab => ?_) R₁ R₂
    · have E := en_sum (en_sub A₁) (en_sub A₂) hd
      rw [hU] at this E
      exact this.move E (en_sub _)
    · rw [mem_filter] at hi hj
      rcases hadj i hi.2 j ⟨hi.1, hj.1, fun h => hj.2.1 (h ▸ hi.2), a, b, hab⟩ with h | h
      · exact hj.2.1 h
      · exact hj.2.2 h
  · -- the side without the root hangs on `v`
    obtain ⟨Y, YB, ⟨y, hy⟩, vY, cY, hY⟩ : ∃ Y : Finset I, Y ⊆ B ∧ Y.Nonempty ∧ v ∉ Y ∧ c ∉ Y ∧
        ∀ x ∈ Y, ∀ u, (RG G B).Adj x u → u ∈ Y ∨ u = v := by
      by_cases hcZ : c ∈ Z
      · refine ⟨{i ∈ B | i ∉ Z ∧ i ≠ v}, filter_subset _ _, ⟨w, mem_filter.2 ⟨wB, wZ, wv⟩⟩,
          fun h => (mem_filter.1 h).2.2 rfl, fun h => (mem_filter.1 h).2.1 hcZ, fun x hx u hu => ?_⟩
        rw [mem_filter] at hx
        by_cases huv : u = v
        · exact Or.inr huv
        refine Or.inl (mem_filter.2 ⟨hu.2.1, fun h => ?_, huv⟩)
        exact (hadj u h x hu.symm).elim hx.2.1 hx.2.2
      · refine ⟨{i ∈ B | i ∈ Z}, filter_subset _ _, ⟨z, mem_filter.2 ⟨ZB hz, hz⟩⟩,
          fun h => vZ (mem_filter.1 h).2, fun h => hcZ (mem_filter.1 h).2, fun x hx u hu => ?_⟩
        exact (hadj x (mem_filter.1 hx).2 u hu).imp_left fun h => mem_filter.2 ⟨hu.2.1, h⟩
    set A₁ := (B \ Y).erase c with hA₁
    have vA₁ : v ∈ A₁ := mem_erase.2 ⟨hvc, mem_sdiff.2 ⟨vB, vY⟩⟩
    have hd : Disjoint A₁ Y := by
      rw [disjoint_left]; intro i h1 h2; exact (mem_sdiff.1 (mem_erase.1 h1).2).2 h2
    have hU : A₁ ∪ Y = B.erase c := by
      ext i
      simp only [hA₁, mem_union, mem_sdiff, mem_erase]
      constructor
      · rintro (⟨h1, h2, h3⟩ | h)
        · exact ⟨h1, h2⟩
        · exact ⟨fun h' => cY (h' ▸ h), YB h⟩
      · rintro ⟨h1, h2⟩
        by_cases h : i ∈ Y
        · exact Or.inr h
        · exact Or.inl ⟨h1, h2, h⟩
    have R₁ := sm (B \ Y) sdiff_subset (fun h => (mem_sdiff.1 (h ▸ YB hy)).2 hy) c
      (mem_sdiff.2 ⟨cB, cY⟩)
    have R₂ := sm (insert v Y) (insert_subset vB YB) (fun h => by
      have := cB
      rw [← h, mem_insert] at this
      exact this.elim (fun h => hvc h.symm) cY) v (mem_insert_self _ _)
    rw [erase_insert vY] at R₂
    have ins : insert v (A₁.erase v) = A₁ := insert_erase vA₁
    have E₁ : En (Sum.elim (fun j : {i // i ∈ A₁.erase v} => j.1) fun _ : Unit => v) A₁ := by
      have := en_sum (en_sub (A₁.erase v)) (en_one v) (disjoint_singleton_right.2 (notMem_erase v A₁))
      rwa [union_comm, ← insert_eq, ins] at this
    have := RL.other S E₁ (en_sub Y) hd cY hvc (fun i hi hiv j hj a b hab => ?_)
      (R₁.move (en_sub _) E₁) R₂
    · have E : En (Sum.elim (fun j : {i // i ∈ A₁.erase v} => j.1)
          (Sum.elim (fun _ : Unit => v) fun j : {i // i ∈ Y} => j.1)) (A₁ ∪ Y) := by
        have := en_sum (en_sub (A₁.erase v)) (en_sum (en_one v) (en_sub Y)
          (disjoint_singleton_left.2 vY)) (by
            rw [disjoint_union_right]
            exact ⟨disjoint_singleton_right.2 (notMem_erase v A₁), hd.mono_left (erase_subset _ _)⟩)
        rwa [← union_assoc, union_comm (A₁.erase v), ← insert_eq, ins] at this
      rw [hU] at this E
      exact this.move E (en_sub _)
    · have hiB : i ∈ B ∧ i ∉ Y := by
        rcases mem_insert.1 hi with rfl | hi
        · exact ⟨cB, cY⟩
        · exact mem_sdiff.1 (mem_erase.1 hi).2
      rcases hY j hj i ⟨YB hj, hiB.1, fun h => hiB.2 (h ▸ hj), b, a, hab.symm⟩ with h | h
      · exact hiB.2 h
      · exact hiv h

end
end Cactus

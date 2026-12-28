import CacMain
import CacBetti

/-!
# Strong laws of parts of a system: renaming, contraction, windows

`SL.window` is Lemma 6.4 and `SL.contract` is Lemma 6.3 of the paper for strong laws of arbitrary systems.
-/

namespace Cactus
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {J T : Type*} [Fintype J] [Fintype T]
  [DecidableEq J] [DecidableEq T]

/-- the system in original terms has degree at most two -/
lemma Sys.ncard {G : SimpleGraph (I × Fin (2 * 2))} (S : Sys (G : SimpleGraph (I × L)))
    (v : I × Fin (2 * 2)) : (G.neighborSet v).ncard ≤ 2 := by
  classical
  refine (S.deg v.1 v.2).trans' (le_of_eq ?_)
  have e : G.neighborSet v = ((univ.filter fun w : I × L => G.Adj v w : Finset (I × L)) :
      Set (I × L)) := by ext w; simp
  rw [e, Set.ncard_coe_finset, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  unfold dout cf
  rw [card_filter]
  simp

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
lemma dg_comap (G : SimpleGraph (I × L)) {r : J → I} {A : Finset I} (e : En r A) (j : J) (a : L) :
    dg (G.comap fun v : J × L => (r v.1, v.2)) univ j a = dg G A (r j) a := by
  unfold dg
  refine sum_bij (fun j _ => r j) (fun j _ => e.mem j) (fun i _ j _ h => e.inj h) (fun i hi => ?_)
    fun j _ => rfl
  obtain ⟨j, hj⟩ := e.surj i hi
  exact ⟨j, mem_univ _, hj⟩

omit [Fintype I] [DecidableEq I] in
lemma SL.of_comap {G : SimpleGraph (I × L)} {r : J → I} {A : Finset I} (e : En r A)
    (h : SL (G.comap fun v : J × L => (r v.1, v.2)) id univ) : SL G r A := by
  obtain ⟨P, p1, p2, p3, p4⟩ := h
  refine ⟨P, p1, p2, p3, fun k hk ne => p4 k (fun j w h => ?_) ne⟩
  have : hosts (G.comap fun v : J × L => (r v.1, v.2)) univ j = hosts G A (r j) := by
    ext a; rw [mem_hosts, mem_hosts, dg_comap G e]
  beta_reduce
  rw [id, this]
  exact hk j w h

/-- systems with fewer than `n` rows have strong laws, if the number of independent cycles of the row
graph is in the class `q` -/
def Fewer (q : ℤ → Prop) (n : ℕ) : Prop := ∀ m < n, ∀ G : SimpleGraph (Fin m × Fin (2 * 2)),
  (∀ i a b, ¬ G.Adj (i, a) (i, b)) → (∀ v, (G.neighborSet v).ncard ≤ 2) →
  q (beta (Thick.rowsOf G)) → ∃ P, Strong G P

lemma SL.of_fewer {q : ℤ → Prop} (down : ∀ x y, x ≤ y → q y → q x) (F : Fewer q (Fintype.card I))
    {G : SimpleGraph (I × L)} (S : Sys G) {A : Finset I} (hA : A.card < Fintype.card I)
    (hq : q (beta (Thick.rowsOf (sub G A)))) : SL G (fun j : A => j.1) A := by
  set e : Fin A.card ≃ A := A.equivFin.symm with he
  have E : En (fun j => (e j).1) A := ⟨fun i j h => e.injective (Subtype.ext h), fun j => (e j).2,
    fun i hi => ⟨e.symm ⟨i, hi⟩, by simp⟩⟩
  have S' : Sys (G.comap fun v : Fin A.card × L => ((e v.1).1, v.2)) :=
    ⟨fun i a b h => S.rows _ a b h, fun i a => by
      have := dg_comap G E i a
      unfold dg at this
      rw [this]
      exact S.le A _ a⟩
  obtain ⟨P, p1, p2, p3, p4⟩ := F _ hA _ S'.rows S'.ncard (down _ _
    (beta_le (T := Thick.rowsOf (sub G A)) e e.injective fun x y ⟨h, a, b, hab⟩ => ⟨e.injective.ne h, a, b, hab⟩) hq)
  have h : SL (G.comap fun v : Fin A.card × L => ((e v.1).1, v.2)) id univ := by
    have := (strong_iff _).1 ⟨P, p1, p2, p3, p4⟩
    convert this
  exact (SL.of_comap E h).move E (en_sub A)

omit [DecidableEq I] in
lemma beta_sub (G : SimpleGraph (I × Fin (2 * 2))) (A : Finset I) :
    beta (Thick.rowsOf (sub G A)) ≤ beta (Thick.rowsOf G) :=
  beta_le Subtype.val Subtype.val_injective fun _ _ ⟨h, a, b, hab⟩ =>
    ⟨fun h' => h (Subtype.ext h'), a, b, hab⟩

/-! ### Independent parts -/

omit [Fintype I] in
/-- a law for rows without conflicts with the root -/
lemma SL.rooted {G : SimpleGraph (I × L)} {r : J → I} {A : Finset I} {c : I}
    (hc : ∀ j a b, ¬ G.Adj (c, a) (r j, b)) (h : SL G r A) : RL G r A c := by
  obtain ⟨P, p1, p2, p3, p4⟩ := h
  exact ⟨fun _ => P, ⟨fun _ => p1, fun _ => p2⟩, fun a z hz => ⟨fun j => cf_false (hc j) _ _, p3 z hz⟩,
    (const_rtd p1 p4).mono (fun j => hosts_anti G (subset_insert _ _) _) (empty_subset _)⟩

/-! ### Renaming the labels of the rows -/

/-- the system with renamed labels -/
def ren (G : SimpleGraph (I × L)) (π : I → Equiv.Perm L) : SimpleGraph (I × L) :=
  G.comap fun v => (v.1, π v.1 v.2)

omit [Fintype I] [DecidableEq I] in
lemma cf_ren (G : SimpleGraph (I × L)) (π : I → Equiv.Perm L) (i j : I) (a b : L) :
    cf (ren G π) i j a b = cf G i j (π i a) (π j b) := rfl

omit [Fintype I] [DecidableEq I] in
lemma dg_ren (G : SimpleGraph (I × L)) (π : I → Equiv.Perm L) (B : Finset I) (i : I) (a : L) :
    dg (ren G π) B i a = dg G B i (π i a) := by
  unfold dg
  refine sum_congr rfl fun j _ => ?_
  refine card_bij (fun y _ => π j y) (fun y hy => ?_) (fun y _ y' _ h => (π j).injective h)
    fun y hy => ⟨(π j).symm y, ?_, by simp⟩
  · rw [mem_filter] at hy ⊢; exact ⟨mem_univ _, hy.2⟩
  · rw [mem_filter] at hy ⊢; refine ⟨mem_univ _, ?_⟩; rw [cf_ren]; simpa using hy.2

omit [DecidableEq I] in
lemma Sys.ren {G : SimpleGraph (I × L)} (S : Sys G) (π : I → Equiv.Perm L) : Sys (ren G π) :=
  ⟨fun i a b h => S.rows i _ _ h, fun i a => by
    have := dg_ren G π univ i a
    unfold dg at this
    rw [this]; exact S.deg i _⟩

omit [Fintype I] [DecidableEq I] in
lemma SL.of_ren {G : SimpleGraph (I × L)} {π : I → Equiv.Perm L} {r : J → I} {A : Finset I}
    (h : SL (Cactus.ren G π) r A) : SL G r A := by
  obtain ⟨P, p1, p2, p3, p4⟩ := h
  set E : (J → L) ≃ (J → L) := Equiv.piCongrRight fun j => (π (r j)).symm with hE
  have hEz : ∀ z j, E z j = (π (r j)).symm (z j) := fun z j => rfl
  refine ⟨fun z => P (E z), fun z => p1 _, by rw [Equiv.sum_comp E P, p2], fun z hz i j => ?_,
    fun k hk ne => ?_⟩
  · have := p3 _ hz i j
    rw [cf_ren, hEz, hEz, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact this
  · have := p4 (fun j => (k j).map fun w a => w (π (r j) a)) (fun j w e => ?_) ?_
    · rw [← qf_equiv E] at this
      refine le_of_eq_of_le ?_ this
      congr 1
      funext z z'
      unfold Kr
      refine prod_congr rfl fun j _ => ?_
      rw [hEz, hEz]
      cases h : k j <;> simp [ker, h]
    · obtain ⟨w', h', rfl⟩ := Option.map_eq_some_iff.1 e
      refine (hk j w' h').perm (π (r j)) fun x hx => ?_
      rw [mem_hosts] at hx ⊢
      rw [dg_ren]; exact hx
    · obtain ⟨j, hj⟩ := ne
      exact ⟨j, by simpa using hj⟩

/-! ### Lemma 6.4 for strong laws -/

omit [Fintype I] in
/-- **Lemma 6.4**: the rows `w 0,…,w (k-1)` between the rows `u = r ju` and `v = r jv` are replaced by
the conflicts `M`. -/
lemma SL.window {G G' : SimpleGraph (I × L)} (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b)) {r : J → I}
    {A W : Finset I} {k : ℕ} {w : Fin k → I} {ju jv : J} {H : ℕ → Lk} {M : Lk}
    (rA : ∀ j, r j ∈ A) (R : Rem k H M)
    (h0 : ∀ t : Fin k, (t : ℕ) = 0 → cf G (r ju) (w t) = H 0)
    (h1 : ∀ t : Fin k, (t : ℕ) + 1 = k → cf G (w t) (r jv) = H k)
    (h2 : ∀ s t : Fin k, (t : ℕ) = s + 1 → cf G (w s) (w t) = H (s + 1))
    (no : ∀ s t : Fin k, (s : ℕ) + 1 < t → ∀ a b, cf G (w s) (w t) a b = false)
    (out : ∀ j (t : Fin k) a b, cf G (r j) (w t) a b = true →
      (j = ju ∧ (t : ℕ) = 0) ∨ (j = jv ∧ (t : ℕ) + 1 = k))
    (g1 : ∀ i j a b, cf G (r i) (r j) a b = true → cf G' (r i) (r j) a b = true)
    (g2 : ∀ a b, M a b = true → cf G' (r ju) (r jv) a b = true)
    (g3 : ∀ j, hosts G (A ∪ W) (r j) ⊆ hosts G' A (r j))
    (g4 : ∀ t : Fin k, hosts G (A ∪ W) (w t) ⊆ hst H (ps k t))
    (h : SL G' r A) : SL G (Sum.elim r w) (A ∪ W) := by
  obtain ⟨P, p1, p2, p3, p4⟩ := h
  have F : ∀ {x y : Bool}, (x = true → y = true) → y = false → x = false := by decide
  have k1 : IsKer fun _ : L => P := ⟨fun _ => p1, fun _ => p2⟩
  have k3 := const_rtd p1 p4
  obtain ⟨-, -, -, FQ⟩ := R
  obtain ⟨θ, θ0, θ1, θL, c1, c2⟩ := exists_theta k1 (u := fun _ z => z ju) (v := fun _ z => z jv)
    (k3.uniform k1 ju) (k3.uniform k1 jv) (M := M)
    (fun a z hz => F (g2 _ _) (p3 z hz ju jv))
    (G := fun x y w => Legal (ps k) k H x y w) FQ
  have ke := k1.ext θ0 θ1
  refine ⟨push (ext (fun _ => P) θ) fun _ => 1 / 4, fun z => push_nn ke.nn (fun _ => by norm_num) z,
    sum_push4 ke, fun z hz => ?_, ?_⟩
  · obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero hz
    have ha := right_ne_zero_of_mul ha
    have q3 := p3 _ (left_ne_zero_of_mul ha)
    have l := θL a _ _ (left_ne_zero_of_mul ha) (right_ne_zero_of_mul ha)
    beta_reduce at l
    have c : ∀ j t, cf G (r j) (w t) (z (.inl j)) (z (.inr t)) = false := fun j t => by
      cases hx : cf G (r j) (w t) (z (.inl j)) (z (.inr t)) with
      | false => rfl
      | true =>
        rcases out j t _ _ hx with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
        · rw [h0 t ht, l.first t (by unfold ps; omega)] at hx; cases hx
        · rw [cf_symm, h1 t ht, l.last t (by unfold ps; omega)] at hx; cases hx
    have step : ∀ s t : Fin k, (s : ℕ) < t → cf G (w s) (w t) (z (.inr s)) (z (.inr t)) = false :=
        fun s t hst => by
      rcases Nat.lt_or_ge ((s : ℕ) + 1) t with h | h
      · exact no s t h _ _
      · have h' : (t : ℕ) = s + 1 := by omega
        rw [h2 s t h']
        exact l.step s t (by unfold ps; omega)
    rintro (i | s) (j | t)
    · exact F (g1 _ _ _ _) (q3 i j)
    · exact c i t
    · rw [cf_symm]; exact c j s
    · rcases lt_trichotomy (s : ℕ) t with h | h | h
      · exact step s t h
      · obtain rfl : s = t := Fin.ext h
        exact cf_false (rows _) _ _
      · rw [cf_symm]; exact step t s h
  · refine of_const (h := _) (D := ∅) fun k hk ne => ?_
    have := ((Rtd.extend k1 θ0 θ1 k3 c1 c2).mono
      (h' := fun j => hosts G (A ∪ W) (Sum.elim r w j)) ?_ subset_rfl) k hk ne
    · exact ⟨this.1.2, this.2⟩
    · rintro (j | t); exacts [g3 j, g4 t]

/-! ### Lemma 6.3 for strong laws -/

/-- the labels of the contracted row: 0, 1 come from the row `s` and 2, 3 from `r` -/
def ctm (r s : I) (v : I × L) : I × L := if v.1 = r ∧ v.2 < 2 then (s, v.2) else v

/-- the contracted system, the row `s` is left without conflicts -/
def ctr (G : SimpleGraph (I × L)) (r s : I) : SimpleGraph (I × L) where
  Adj v w := v.1 ≠ w.1 ∧ v.1 ≠ s ∧ w.1 ≠ s ∧ G.Adj (ctm r s v) (ctm r s w)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype I] in
lemma ctm_inj {r s : I} {v w : I × L} (hv : v.1 ≠ s) (hw : w.1 ≠ s) (h : ctm r s v = ctm r s w) :
    v = w := by
  unfold ctm at h
  split_ifs at h with h1 h2 h2
  · exact Prod.ext (h1.1.trans h2.1.symm) (Prod.ext_iff.1 h).2
  · exact absurd (Prod.ext_iff.1 h).1.symm hw
  · exact absurd (Prod.ext_iff.1 h).1 hv
  · exact h

lemma ctr_sys {G : SimpleGraph (I × L)} (S : Sys G) (r s : I) : Sys (ctr G r s) := by
  refine sys_of (fun i a b h => h.1 rfl) fun v => ?_
  refine le_trans ?_ (S.ncard (ctm r s v))
  exact Set.ncard_le_ncard_of_injOn (ctm r s) (fun w hw => hw.2.2.2)
    (fun w hw w' hw' h => ctm_inj hw.2.2.1 hw'.2.2.1 h) (Set.toFinite _)

/-- the four labels of a `K₂₂` have no other conflicts -/
lemma k22_only {G : SimpleGraph (I × L)} (S : Sys G) {r s : I}
    (hK : ∀ a b : L, a < 2 → 2 ≤ b → G.Adj (r, a) (s, b)) :
    (∀ a : L, a < 2 → ∀ i b, G.Adj (r, a) (i, b) → i = s ∧ 2 ≤ b) ∧
      ∀ b : L, 2 ≤ b → ∀ i a, G.Adj (s, b) (i, a) → i = r ∧ a < 2 := by
  have two : ∀ (v w₁ w₂ : I × L), w₁ ≠ w₂ → G.Adj v w₁ → G.Adj v w₂ → ∀ w, G.Adj v w →
      w = w₁ ∨ w = w₂ := fun v w₁ w₂ hne e₁ e₂ w e => by
    have : ({w₁, w₂} : Set (I × L)) = G.neighborSet v :=
      Set.eq_of_subset_of_ncard_le (by rintro x (rfl | rfl); exacts [e₁, e₂])
        (by rw [Set.ncard_pair hne]; exact S.ncard v) (Set.toFinite _)
    have hw : w ∈ G.neighborSet v := e
    rw [← this] at hw
    exact hw
  have nr : ∀ a : L, a < 2 → ∀ i b, G.Adj (r, a) (i, b) → i = s ∧ 2 ≤ b := fun a ha i b e => by
    rcases two _ (s, 2) (s, 3) (by simp) (hK a 2 ha le_rfl) (hK a 3 ha (by decide)) _ e with h | h
    · cases h; exact ⟨rfl, le_rfl⟩
    · cases h; exact ⟨rfl, by decide⟩
  have ns : ∀ b : L, 2 ≤ b → ∀ i a, G.Adj (s, b) (i, a) → i = r ∧ a < 2 := fun b hb i a e => by
    rcases two _ (r, 0) (r, 1) (by simp) (hK 0 b (by decide) hb).symm (hK 1 b (by decide) hb).symm _ e
      with h | h
    · cases h; exact ⟨rfl, by decide⟩
    · cases h; exact ⟨rfl, by decide⟩
  exact ⟨nr, ns⟩

/-- **Lemma 6.3**: the labels 0, 1 of `r` and 2, 3 of `s` form a `K₂₂`. -/
lemma SL.contract {G : SimpleGraph (I × L)} (S : Sys G) {r s : I} (hrs : r ≠ s)
    (hK : ∀ a b : L, a < 2 → 2 ≤ b → G.Adj (r, a) (s, b))
    (h : SL (ctr G r s) (fun j : (univ.erase s : Finset I) => j.1) (univ.erase s)) : SL G id univ := by
  obtain ⟨nr, ns⟩ := k22_only S hK
  have rs : r ∈ univ.erase s := mem_erase.2 ⟨hrs, mem_univ _⟩
  set A := (univ.erase s).erase r with hA
  have E₁ : En (Sum.elim (fun j : {i // i ∈ A} => j.1) fun _ : Unit => r) (univ.erase s) := by
    have := en_sum (en_sub A) (en_one r) (disjoint_singleton_right.2 (notMem_erase r _))
    rwa [union_comm, ← insert_eq, insert_erase rs] at this
  obtain ⟨P, p1, p2, p3, p4⟩ := h.move (en_sub _) E₁
  have k1 : IsKer fun _ : L => P := ⟨fun _ => p1, fun _ => p2⟩
  have hf : ∀ {i a}, a ∈ hosts G univ i ↔ ∀ w, ¬ G.Adj (i, a) w := fun {i a} => by
    have := hosts_univ G i
    rw [← this]; unfold Hosts; simp
  have hf' : ∀ {i a}, (∀ w, ¬ (ctr G r s).Adj (i, a) w) → a ∈ hosts (ctr G r s) (univ.erase s) i :=
    fun {i a} h => by
      refine hosts_anti _ (subset_univ _) _ ?_
      have := hosts_univ (ctr G r s) i
      rw [← this]; unfold Hosts; simpa using h
  have W : Weak ctK (Sum.elim (fun _ : Unit => hosts G univ r) fun _ : Unit => hosts G univ s)
      (hosts (ctr G r s) (univ.erase s) r) := by
    have r0 : ∀ a : L, a < 2 → a ∉ hosts G univ r := fun a ha h => hf.1 h _ (hK a 2 ha le_rfl)
    have s2 : ∀ b : L, 2 ≤ b → b ∉ hosts G univ s := fun b hb h =>
      hf.1 h _ (hK 0 b (by decide) hb).symm
    refine weak_contract ⟨r0 0 (by decide), r0 1 (by decide)⟩ ⟨s2 2 le_rfl, s2 3 (by decide)⟩
      (union_subset (fun a ha => hf' fun w hw => ?_) fun a ha => hf' fun w hw => ?_)
    · have ha2 : ¬ a < 2 := fun h => r0 a h ha
      have := hw.2.2.2
      rw [ctm, ite_eq_right (by simpa using ha2)] at this
      exact hf.1 ha _ this
    · have ha2 : a < 2 := by by_contra h; exact s2 a (not_lt.1 h) ha
      have := hw.2.2.2
      rw [ctm, ite_eq_left ⟨rfl, ha2⟩] at this
      exact hf.1 ha _ this
  have R := Rtd.subst k1 isKer_ctK (const_rtd p1 p4) W
  have ks := k1.subst isKer_ctK
  have res : SL G (Sum.elim (fun j : {i // i ∈ A} => j.1) (Sum.elim (fun _ : Unit => r) fun _ : Unit => s))
      univ := by
    refine ⟨push (subst (fun _ => P) ctK) fun _ => 1 / 4,
      fun z => push_nn ks.nn (fun _ => by norm_num) z, sum_push4 ks, fun z hz => ?_, ?_⟩
    · obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero hz
      obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ha)
      have q3 := p3 _ (left_ne_zero_of_mul hq)
      set x := z (.inr (.inl ())) with hx
      set y := z (.inr (.inr ())) with hy
      have c : (2 ≤ q ∧ x = q ∧ 2 ≤ y) ∨ (q < 2 ∧ y = q ∧ x < 2) := by
        by_contra h
        exact right_ne_zero_of_mul hq (ite_eq_right h)
      have ne : ∀ j : {i // i ∈ A}, j.1 ≠ r ∧ j.1 ≠ s := fun j =>
        ⟨(mem_erase.1 j.2).1, (mem_erase.1 (mem_erase.1 j.2).2).1⟩
      have oc : ∀ (j : {i // i ∈ A}) b, ctm r s (j.1, b) = (j.1, b) := fun j b =>
        ite_eq_right fun h => (ne j).1 h.1
      have cr : ∀ j : {i // i ∈ A}, ¬ G.Adj (j.1, z (.inl j)) (r, x) := fun j e => by
        rcases c with ⟨c1, c2, -⟩ | ⟨-, -, c3⟩
        · have := q3 (.inl j) (.inr ())
          simp only [cf, decide_eq_false_iff_not] at this
          refine this ⟨(ne j).1, (ne j).2, hrs, ?_⟩
          change G.Adj (ctm r s (j.1, z (.inl j))) (ctm r s (r, q))
          rw [oc, ctm, ite_eq_right (by simpa using c1), ← c2]
          exact e
        · exact (ne j).2 (nr x c3 _ _ e.symm).1
      have cs : ∀ j : {i // i ∈ A}, ¬ G.Adj (j.1, z (.inl j)) (s, y) := fun j e => by
        rcases c with ⟨-, -, c3⟩ | ⟨c1, c2, -⟩
        · exact (ne j).1 (ns y c3 _ _ e.symm).1
        · have := q3 (.inl j) (.inr ())
          simp only [cf, decide_eq_false_iff_not] at this
          refine this ⟨(ne j).1, (ne j).2, hrs, ?_⟩
          change G.Adj (ctm r s (j.1, z (.inl j))) (ctm r s (r, q))
          rw [oc, ctm, ite_eq_left ⟨rfl, c1⟩, ← c2]
          exact e
      have crs : ¬ G.Adj (r, x) (s, y) := fun e => by
        rcases c with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
        · exact absurd (ns y c3 _ _ e.symm).2 (not_lt.2 (c2 ▸ c1))
        · exact absurd (nr x c3 _ _ e).2 (not_le.2 (c2 ▸ c1))
      have cfn : ∀ {i j a b}, ¬ G.Adj (i, a) (j, b) → cf G i j a b = false := fun h => by
        simpa [cf] using h
      rintro (j | j | j) (j' | j' | j')
      · have := q3 (.inl j) (.inl j')
        simp only [cf, decide_eq_false_iff_not] at this
        refine cfn fun e => this ⟨fun h => ?_, (ne j).2, (ne j').2, ?_⟩
        · have h : j.1 = j'.1 := h
          obtain rfl : j = j' := Subtype.ext h
          exact S.rows _ _ _ e
        · change G.Adj (ctm r s (j.1, z (.inl j))) (ctm r s (j'.1, z (.inl j')))
          rw [oc, oc]; exact e
      · exact cfn (cr j)
      · exact cfn (cs j)
      · exact cfn fun e => cr j' e.symm
      · exact cfn (S.rows _ _ _)
      · exact cfn crs
      · exact cfn fun e => cs j' e.symm
      · exact cfn fun e => crs e.symm
      · exact cfn (S.rows _ _ _)
    · refine of_const (h := _) (D := ∅) fun k hk ne => ?_
      have := (R.mono (h' := fun j => hosts G univ (Sum.elim (fun j : {i // i ∈ A} => j.1)
        (Sum.elim (fun _ : Unit => r) fun _ : Unit => s) j)) ?_ subset_rfl) k hk ne
      · exact ⟨this.1.2, this.2⟩
      · rintro (j | j | j)
        · intro a ha
          refine hf' fun w hw => ?_
          have := hw.2.2.2
          rw [ctm, ite_eq_right fun h => (mem_erase.1 j.2).1 h.1] at this
          exact hf.1 ha _ this
        · exact subset_rfl
        · exact subset_rfl
  refine res.move ⟨?_, fun _ => mem_univ _, fun i _ => ?_⟩
    ⟨Function.injective_id, fun _ => mem_univ _, fun i _ => ⟨i, rfl⟩⟩
  · refine Sum.elim_injective.2 ⟨Subtype.val_injective, Sum.elim_injective.2
      ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => hrs⟩, ?_⟩
    rintro j (t | t) h
    · exact (mem_erase.1 j.2).1 h
    · exact (mem_erase.1 (mem_erase.1 j.2).2).1 h
  · by_cases h1 : i = s
    · exact ⟨.inr (.inr ()), h1.symm⟩
    · by_cases h2 : i = r
      · exact ⟨.inr (.inl ()), h2.symm⟩
      · exact ⟨.inl ⟨i, mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, mem_univ _⟩⟩⟩, rfl⟩

/-- the contraction does not increase the number of independent cycles -/
lemma beta_ctr {G : SimpleGraph (I × Fin (2 * 2))} (S : Sys (G : SimpleGraph (I × L))) {r s : I}
    (hrs : r ≠ s) (hK : ∀ a b : L, a < 2 → 2 ≤ b → G.Adj (r, a) (s, b)) :
    beta (Thick.rowsOf (sub (ctr G r s) (univ.erase s))) ≤ beta (Thick.rowsOf G) := by
  obtain ⟨nr, ns⟩ := k22_only S hK
  have rA : r ∈ univ.erase s := mem_erase.2 ⟨hrs, mem_univ _⟩
  set φ : I → (univ.erase s : Finset I) := fun x => if h : x = s then ⟨r, rA⟩ else
    ⟨x, mem_erase.2 ⟨h, mem_univ _⟩⟩ with hφ
  have φs : φ s = ⟨r, rA⟩ := by simp [hφ]
  have φn : ∀ x (h : x ≠ s), φ x = ⟨x, mem_erase.2 ⟨h, mem_univ _⟩⟩ := fun x h => by simp [hφ, h]
  have hadj : (Thick.rowsOf G).Adj r s := ⟨hrs, 0, 2, hK 0 2 (by decide) le_rfl⟩
  -- an edge at `s`
  have es : ∀ y a b, y ≠ r → y ≠ s → G.Adj (s, a) (y, b) →
      (Thick.rowsOf (sub (ctr G r s) (univ.erase s))).Adj (φ s) (φ y) := fun y a b yr ys h => by
    rw [φs, φn y ys]
    have ha : a < 2 := by by_contra h'; exact yr (ns a (not_lt.1 h') _ _ h).1
    refine ⟨fun h' => yr (congrArg Subtype.val h').symm, a, b, fun h' => yr h'.symm, hrs, ys, ?_⟩
    change G.Adj (ctm r s (r, a)) (ctm r s (y, b))
    rw [ctm, ctm, ite_eq_left ⟨rfl, ha⟩, ite_eq_right fun h' => yr h'.1]
    exact h
  -- the other edges
  have eo : ∀ x y a b, x ≠ s → y ≠ s → x ≠ y → G.Adj (x, a) (y, b) →
      (Thick.rowsOf (sub (ctr G r s) (univ.erase s))).Adj (φ x) (φ y) := fun x y a b xs ys xy h => by
    rw [φn x xs, φn y ys]
    refine ⟨fun h' => xy (congrArg Subtype.val h'), a, b, xy, xs, ys, ?_⟩
    change G.Adj (ctm r s (x, a)) (ctm r s (y, b))
    rw [ctm, ctm, ite_eq_right, ite_eq_right]
    · exact h
    · rintro ⟨h1, h2⟩
      dsimp only at h1 h2
      subst h1; exact xs (nr b h2 _ _ h.symm).1
    · rintro ⟨h1, h2⟩
      dsimp only at h1 h2
      subst h1; exact ys (nr a h2 _ _ h).1
  refine beta_contract φ (fun x => ⟨x.1, by rw [φn x.1 (mem_erase.1 x.2).1]⟩) {s(r, s)} ?_ ?_ ?_ ?_
  · intro z hz
    rw [mem_coe, mem_singleton] at hz
    rw [hz]; exact hadj
  · rintro x y ⟨xy, a, b, h⟩
    by_cases xs : x = s
    · subst xs
      by_cases yr : y = r
      · subst yr; exact Or.inl (by rw [φs, φn y hrs])
      · exact Or.inr (es y a b yr xy.symm h)
    · by_cases ys : y = s
      · subst ys
        by_cases xr : x = r
        · subst xr; exact Or.inl (by rw [φs, φn x hrs])
        · exact Or.inr (es x b a xr xy h.symm).symm
      · exact Or.inr (eo x y a b xs ys xy h)
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨xy, a, b, -, -, -, h⟩
    have xs := (mem_erase.1 hx).1
    have ys := (mem_erase.1 hy).1
    have xy : x ≠ y := fun h' => xy (Subtype.ext h')
    change G.Adj (ctm r s (x, a)) (ctm r s (y, b)) at h
    unfold ctm at h
    dsimp only at h
    split_ifs at h with h1 h2 h2
    · exact absurd (h1.1.trans h2.1.symm) xy
    · obtain ⟨rfl, -⟩ := h1
      exact ⟨s, y, ⟨ys.symm, a, b, h⟩, by
        rw [mem_singleton, Sym2.eq_iff]; rintro (⟨h1, -⟩ | ⟨-, h1⟩)
        exacts [hrs h1.symm, xy h1.symm], φs, φn y ys⟩
    · obtain ⟨rfl, -⟩ := h2
      exact ⟨x, s, ⟨xs, a, b, h⟩, by
        rw [mem_singleton, Sym2.eq_iff]; rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        exacts [xy h1, xs h1], φn x xs, φs⟩
    · exact ⟨x, y, ⟨xy, a, b, h⟩, by
        rw [mem_singleton, Sym2.eq_iff]; rintro (⟨-, h1⟩ | ⟨h1, -⟩)
        exacts [ys h1, xs h1], φn x xs, φn y ys⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
      card_erase_of_mem (mem_univ _), card_univ, card_singleton]
    omega

end
end Cactus

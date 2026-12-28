import CacRename

/-!
# Contracting a K₂₂ of a cycle

This is Lemma 6.3 for cycles of rows with a rooted law. The link `i` is deleted and its two rows become one.
-/

namespace Cactus
open Finset
noncomputable section

/-- a cycle of rows with nonempty links and at most two conflicts at each label -/
structure V (n : ℕ) (H : ℕ → Lk) : Prop where
  ne : ∀ i ≤ n, ∃ a b, H i a b = true
  deg : ∀ i < n, ∀ x, din (H i) x + dout (H (i + 1)) x ≤ 2
  root : ∀ a, dout (H 0) a + din (H n) a ≤ 2

lemma V.rn {n : ℕ} {H : ℕ → Lk} (h : V n H) (π : ℕ → Equiv.Perm L) (e : π (n + 1) = π 0) :
    V n (rn π H) := by
  refine ⟨fun i hi => ?_, fun i hi x => ?_, fun a => ?_⟩
  · obtain ⟨a, b, hab⟩ := h.ne i hi
    exact ⟨(π i).symm a, (π (i + 1)).symm b, by unfold Cactus.rn; simpa using hab⟩
  · rw [din_rn, dout_rn]; exact h.deg i hi _
  · rw [din_rn, dout_rn, e]; exact h.root _

lemma V.rv {n : ℕ} {H : ℕ → Lk} (h : V n H) : V n (rv n H) := by
  refine ⟨fun i _ => ?_, fun i hi x => ?_, fun a => ?_⟩
  · obtain ⟨a, b, hab⟩ := h.ne (n - i) (by omega)
    exact ⟨b, a, hab⟩
  · rw [din_rv, dout_rv, add_comm, show n - i = n - (i + 1) + 1 by omega]
    exact h.deg _ (by omega) x
  · rw [din_rv, dout_rv, add_comm, Nat.sub_zero, Nat.sub_self]; exact h.root a

/-- the link `i` is deleted -/
def del (H : ℕ → Lk) (i j : ℕ) : Lk := if j < i then H j else H (j + 1)

lemma del_lt {H : ℕ → Lk} {i j : ℕ} (h : j < i) : del H i j = H j := ite_eq_left h
lemma del_ge {H : ℕ → Lk} {i j : ℕ} (h : i ≤ j) : del H i j = H (j + 1) := ite_eq_right (by omega)

/-- the K₂₂ between the labels 0, 1 and the labels 2, 3 -/
def K22 (K : Lk) : Prop := K 0 2 = true ∧ K 0 3 = true ∧ K 1 2 = true ∧ K 1 3 = true

lemma two_hi {P : L → Bool} {m : ℕ} (h : #{y | P y = true} + m ≤ 2) (h2 : P 2 = true)
    (h3 : P 3 = true) : P 0 = false ∧ P 1 = false ∧ m = 0 := by
  rw [card_filter, Fin.sum_univ_four, h2, h3] at h
  cases h0 : P 0 <;> cases h1 : P 1 <;> rw [h0, h1] at h <;> simp at h ⊢ <;> omega

lemma two_lo {P : L → Bool} {m : ℕ} (h : #{y | P y = true} + m ≤ 2) (h2 : P 0 = true)
    (h3 : P 1 = true) : P 2 = false ∧ P 3 = false ∧ m = 0 := by
  rw [card_filter, Fin.sum_univ_four, h2, h3] at h
  cases h0 : P 2 <;> cases h1 : P 3 <;> rw [h0, h1] at h <;> simp at h ⊢ <;> omega

/-- the labels of the K₂₂ have no other conflicts; `A`, `B` are the links next to it -/
structure Full (A K B : Lk) : Prop where
  a : ∀ x < 2, din A x = 0
  b : ∀ y, 2 ≤ y → dout B y = 0
  lo : ∀ x < 2, ∀ y < 2, K x y = false
  hi : ∀ x, 2 ≤ x → ∀ y, 2 ≤ y → K x y = false
  da : ∀ x < 2, 2 ≤ dout K x

lemma Full.of {A K B : Lk} (k : K22 K) (h1 : ∀ x, din A x + dout K x ≤ 2)
    (h2 : ∀ y, din K y + dout B y ≤ 2) : Full A K B := by
  obtain ⟨k02, k03, k12, k13⟩ := k
  have a0 := two_hi (P := K 0) (m := din A 0) (by have := h1 0; rw [add_comm]; exact this) k02 k03
  have a1 := two_hi (P := K 1) (m := din A 1) (by have := h1 1; rw [add_comm]; exact this) k12 k13
  have b2 := two_lo (P := fun x => K x 2) (m := dout B 2) (h2 2) k02 k12
  have b3 := two_lo (P := fun x => K x 3) (m := dout B 3) (h2 3) k03 k13
  refine ⟨forall4.2 ?_, forall4.2 ?_, forall4.2 ⟨?_, ?_, ?_, ?_⟩, forall4.2 ⟨?_, ?_, ?_, ?_⟩,
    forall4.2 ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ⟨fun _ => a0.2.2, fun _ => a1.2.2, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => b2.2.2, fun _ => b3.2.2⟩
  · exact fun _ => forall4.2 ⟨fun _ => a0.1, fun _ => a0.2.1, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  · exact fun _ => forall4.2 ⟨fun _ => a1.1, fun _ => a1.2.1, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)
  · exact fun _ => forall4.2 ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => b2.1, fun _ => b3.1⟩
  · exact fun _ => forall4.2 ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => b2.2.1, fun _ => b3.2.1⟩
  · intro _
    unfold dout
    rw [card_filter, Fin.sum_univ_four, k02, k03]; simp
  · intro _
    unfold dout
    rw [card_filter, Fin.sum_univ_four, k12, k13]; simp
  · exact fun h => absurd h (by decide)
  · exact fun h => absurd h (by decide)

/-- the pairs of labels that the contracted row allows -/
lemma ct_ne {q x y : L} (h : ct q x y ≠ 0) :
    (2 ≤ q ∧ x = q ∧ 2 ≤ y) ∨ (q < 2 ∧ y = q ∧ x < 2) := by
  by_contra h'
  exact h (by unfold ct; rw [ite_eq_right h'])

theorem RC.contract {n i : ℕ} {H : ℕ → Lk} (h1 : 1 ≤ i) (hi : i ≤ n) (hV : V (n + 1) H)
    (k : K22 (H i)) (h : RC n (del H i)) : RC (n + 1) H := by
  have F : Full (H (i - 1)) (H i) (H (i + 1)) := by
    refine Full.of k (fun x => ?_) fun y => hV.deg i (by omega) y
    have := hV.deg (i - 1) (by omega) x
    rwa [Nat.sub_add_cancel h1] at this
  -- positions of the rows of the contracted cycle
  set p₁ : {j : Fin n // (j : ℕ) + 1 ≠ i} ⊕ Unit → ℕ := Sum.elim (fun j => (j : ℕ) + 1) fun _ => i
    with hp₁
  set p₂ : {j : Fin n // (j : ℕ) + 1 ≠ i} ⊕ (Unit ⊕ Unit) → ℕ :=
    Sum.elim (fun j => if (j : ℕ) + 1 < i then (j : ℕ) + 1 else (j : ℕ) + 2)
      (Sum.elim (fun _ => i) fun _ => i + 1) with hp₂
  have e₁ : Enu p₁ n := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨j, hj⟩ | j) (⟨j', hj'⟩ | j') h <;> simp only [hp₁, Sum.elim_inl, Sum.elim_inr] at h
      · congr 2; exact Fin.ext (by omega)
      · exact absurd h hj
      · exact absurd h.symm hj'
      · rfl
    · rintro (j | j) <;> simp only [hp₁, Sum.elim_inl, Sum.elim_inr] <;> omega
    · rintro (j | j) <;> simp only [hp₁, Sum.elim_inl, Sum.elim_inr] <;> omega
    · intro m m1 m2
      by_cases hm : m = i
      · exact ⟨.inr (), hm.symm⟩
      · exact ⟨.inl ⟨⟨m - 1, by omega⟩, by simp; omega⟩, by simp [hp₁]; omega⟩
  have e₂ : Enu p₂ (n + 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨j, hj⟩ | j | j) (⟨j', hj'⟩ | j' | j') h <;>
        simp only [hp₂, Sum.elim_inl, Sum.elim_inr] at h
      · congr 2; refine Fin.ext ?_; split_ifs at h <;> omega
      · split_ifs at h <;> omega
      · split_ifs at h <;> omega
      · split_ifs at h <;> omega
      · rfl
      · omega
      · split_ifs at h <;> omega
      · omega
      · rfl
    · rintro (j | j | j) <;> simp only [hp₂, Sum.elim_inl, Sum.elim_inr] <;> try split_ifs
      all_goals omega
    · rintro (j | j | j) <;> simp only [hp₂, Sum.elim_inl, Sum.elim_inr] <;> try split_ifs
      all_goals omega
    · intro m m1 m2
      by_cases hm : m = i
      · exact ⟨.inr (.inl ()), hm.symm⟩
      · by_cases hm' : m = i + 1
        · exact ⟨.inr (.inr ()), hm'.symm⟩
        · by_cases hl : m < i
          · refine ⟨.inl ⟨⟨m - 1, by omega⟩, by simp; omega⟩, ?_⟩
            simp only [hp₂, Sum.elim_inl]
            rw [ite_eq_left (by omega)]; omega
          · refine ⟨.inl ⟨⟨m - 2, by omega⟩, by simp; omega⟩, ?_⟩
            simp only [hp₂, Sum.elim_inl]
            rw [ite_eq_right (by omega)]; omega
  obtain ⟨κ, k1, k2, k3⟩ := h.move (enu_ps n) e₁
  refine RCp.move e₂ (enu_ps _) ⟨subst κ ctK, k1.subst isKer_ctK, fun a z hz => ?_, ?_⟩
  · -- legality
    obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero hz
    have l := k2 a _ (left_ne_zero_of_mul hq)
    have c := ct_ne (right_ne_zero_of_mul hq)
    beta_reduce at c
    set x := z (.inr (.inl ())) with hx
    set y := z (.inr (.inr ())) with hy
    have tox : ∀ w, del H i (i - 1) w q = false → H (i - 1) w x = false := fun w hw => by
      rw [del_lt (by omega)] at hw
      rcases c with c | c
      · rw [c.2.1]; exact hw
      · exact din_eq_zero.1 (F.a x c.2.2) w
    have frm : ∀ w, del H i i q w = false → H (i + 1) y w = false := fun w hw => by
      rw [del_ge le_rfl] at hw
      rcases c with c | c
      · exact dout_eq_zero.1 (F.b y c.2.2) w
      · rw [c.2.1]; exact hw
    have mid : H i x y = false := by
      rcases c with c | c
      · exact F.hi x (by rw [c.2.1]; exact c.1) y c.2.2
      · exact F.lo x c.2.2 y (by rw [c.2.1]; exact c.1)
    refine ⟨?_, ?_, ?_⟩
    · rintro (j | j | j) hj <;> simp only [hp₂, Sum.elim_inl, Sum.elim_inr] at hj
      · have hj1 : (j : ℕ) + 1 < i ∧ (j : ℕ) = 0 := by split_ifs at hj <;> omega
        have := l.first (.inl j) (by simp only [hp₁, Sum.elim_inl]; omega)
        rwa [del_lt (by omega)] at this
      · subst hj
        exact tox a (l.first (.inr ()) rfl)
      · omega
    · rintro (j | j | j) (j' | j' | j') hj <;> simp only [hp₂, Sum.elim_inl, Sum.elim_inr] at hj ⊢
      · have := l.step (.inl j) (.inl j') (by
          simp only [hp₁, Sum.elim_inl]; split_ifs at hj <;> have := j.2 <;> have := j'.2 <;> omega)
        simp only [hp₁, Sum.elim_inl] at this
        by_cases h2 : (j : ℕ) + 1 < i
        · rw [ite_eq_left h2]; rwa [del_lt h2] at this
        · rw [ite_eq_right h2]; rwa [del_ge (by omega)] at this
      · have hj1 : (j : ℕ) + 1 < i ∧ (j : ℕ) + 1 = i - 1 := by split_ifs at hj <;> omega
        have := l.step (.inl j) (.inr ()) (by simp only [hp₁, Sum.elim_inl, Sum.elim_inr]; omega)
        simp only [hp₁, Sum.elim_inl, Sum.elim_inr, hj1.2] at this
        rw [ite_eq_left hj1.1, hj1.2]
        exact tox _ this
      · exfalso; have := j.2; split_ifs at hj <;> omega
      · exfalso; have := j'.2; split_ifs at hj <;> omega
      · omega
      · exact mid
      · have hj1 : ¬ (j' : ℕ) + 1 < i ∧ (j' : ℕ) = i := by split_ifs at hj <;> omega
        have := l.step (.inr ()) (.inl j') (by simp only [hp₁, Sum.elim_inl, Sum.elim_inr]; omega)
        exact frm _ this
      · omega
      · omega
    · rintro (j | j | j) hj <;> simp only [hp₂, Sum.elim_inl, Sum.elim_inr] at hj ⊢
      · have hj1 : ¬ (j : ℕ) + 1 < i ∧ (j : ℕ) + 1 = n := by split_ifs at hj <;> omega
        have := l.last (.inl j) (by simp only [hp₁, Sum.elim_inl]; omega)
        rwa [del_ge hi] at this
      · omega
      · have hj1 : i = n := by omega
        subst hj1
        exact frm a (l.last (.inr ()) rfl)
  · -- costs
    have w : Weak ctK (Sum.elim (fun _ => hst H i) fun _ => hst H (i + 1)) (hst (del H i) i) := by
      refine weak_contract ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩ fun x hx => ?_
      · have := F.da 0 (by decide); rw [(mem_hst_iff.1 h).2] at this; omega
      · have := F.da 1 (by decide); rw [(mem_hst_iff.1 h).2] at this; omega
      · have := (mem_hst.1 h).1 0; rw [Nat.add_sub_cancel, k.1] at this; cases this
      · have := (mem_hst.1 h).1 0; rw [Nat.add_sub_cancel, k.2.1] at this; cases this
      · rw [mem_union] at hx
        rw [mem_hst_iff, del_lt (by omega), del_ge le_rfl]
        rcases hx with hx | hx
        · have hx2 : 2 ≤ x := by
            by_contra h'
            have := F.da x (not_le.1 h'); rw [(mem_hst_iff.1 hx).2] at this; omega
          exact ⟨(mem_hst_iff.1 hx).1, F.b x hx2⟩
        · have hx2 : x < 2 := by
            by_contra h'
            have h3 := (mem_hst.1 hx).1 0
            rw [Nat.add_sub_cancel] at h3
            have : ∀ x : L, ¬ x < 2 → x = 2 ∨ x = 3 := by decide
            rcases this x h' with rfl | rfl
            · rw [k.1] at h3; cases h3
            · rw [k.2.1] at h3; cases h3
          exact ⟨F.a x hx2, (mem_hst_iff.1 hx).2⟩
    refine (Rtd.subst k1 isKer_ctK k3 w).mono ?_ ?_
    · rintro (j | j | j) x hx <;> simp only [hp₁, hp₂, Sum.elim_inl, Sum.elim_inr] at hx ⊢
      · rw [mem_hst_iff] at hx ⊢
        have := j.2
        by_cases h2 : (j : ℕ) + 1 < i
        · rw [ite_eq_left h2] at hx
          rwa [del_lt h2, del_lt (by omega)]
        · rw [ite_eq_right h2] at hx
          rw [del_ge (by omega), del_ge (by omega)]
          exact hx
      · exact hx
      · exact hx
    · intro a ha
      rw [mem_Dr] at ha ⊢
      rwa [del_lt (by omega), del_ge hi] at ha

theorem RC.contract_root {n : ℕ} {H : ℕ → Lk} (hn : 1 ≤ n) (hV : V (n + 1) H) (k : K22 (H 0))
    (h : RC n (del H 0)) : RC (n + 1) H := by
  have F : Full (H (n + 1)) (H 0) (H 1) :=
    Full.of k (fun x => by rw [add_comm]; exact hV.root x) fun y => hV.deg 0 (by omega) y
  set p : Unit ⊕ Fin n → ℕ := Sum.elim (fun _ => 1) fun j => (j : ℕ) + 2 with hp
  have e : Enu p (n + 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (j | j) (j' | j') h <;> simp only [hp, Sum.elim_inl, Sum.elim_inr] at h
      · rfl
      · omega
      · omega
      · congr 1; exact Fin.ext (by omega)
    · rintro (j | j) <;> simp only [hp, Sum.elim_inl, Sum.elim_inr] <;> omega
    · rintro (j | j) <;> simp only [hp, Sum.elim_inl, Sum.elim_inr] <;> omega
    · intro m m1 m2
      by_cases hm : m = 1
      · exact ⟨.inl (), hm.symm⟩
      · exact ⟨.inr ⟨m - 2, by omega⟩, by simp [hp]; omega⟩
  obtain ⟨κ, k1, k2, k3⟩ := h
  refine RCp.move e (enu_ps _) ⟨rootC κ, k1.rootC, fun a z hz => ?_, ?_⟩
  · obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero hz
    have l := k2 q _ (right_ne_zero_of_mul hq)
    have c := ct_ne (left_ne_zero_of_mul hq)
    set y := z (.inl ()) with hy
    refine ⟨?_, ?_, ?_⟩
    · rintro (j | j) hj <;> simp only [hp, Sum.elim_inl, Sum.elim_inr] at hj
      · rcases c with c | c
        · exact F.hi a (by rw [c.2.1]; exact c.1) y c.2.2
        · exact F.lo a c.2.2 y (by rw [c.2.1]; exact c.1)
      · omega
    · rintro (j | j) (j' | j') hj <;> simp only [hp, Sum.elim_inl, Sum.elim_inr] at hj ⊢
      · omega
      · rcases c with c | c
        · exact dout_eq_zero.1 (F.b y c.2.2) _
        · have := l.first j' (by unfold ps; omega)
          rw [del_ge le_rfl] at this
          change H 1 y _ = false
          rw [c.2.1]; exact this
      · omega
      · have := l.step j j' (by unfold ps; omega)
        rwa [del_ge (by omega)] at this
    · rintro (j | j) hj <;> simp only [hp, Sum.elim_inl, Sum.elim_inr] at hj ⊢
      · omega
      · rcases c with c | c
        · have := l.last j (by unfold ps; omega)
          rw [del_ge (by omega)] at this
          rw [c.2.1]; exact this
        · exact din_eq_zero.1 (F.a a c.2.2) _
  · have h2 : 2 ∉ hst H 1 ∧ 3 ∉ hst H 1 := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := (mem_hst.1 h).1 0; rw [Nat.sub_self, k.1] at this; cases this
      · have := (mem_hst.1 h).1 0; rw [Nat.sub_self, k.2.1] at this; cases this
    have hd : Disjoint (hst H 1) (Dr n (del H 0)) := by
      rw [disjoint_left]
      intro a ha ha'
      rw [mem_Dr, del_ge le_rfl, del_ge (by omega), zero_add, (mem_hst_iff.1 ha).2] at ha'
      have : a < 2 := by
        by_contra h'
        have : ∀ x : L, ¬ x < 2 → x = 2 ∨ x = 3 := by decide
        rcases this a h' with rfl | rfl
        exacts [h2.1 ha, h2.2 ha]
      rw [F.a a this] at ha'
      omega
    refine (Rtd.contract_root k1 k3 h2 hd (D := Dr (n + 1) H) fun a ha => ?_).mono ?_ (Subset.refl _)
    · rw [mem_Dr]
      by_cases h' : a < 2
      · exact (F.da a h').trans (Nat.le_add_right _ _)
      · rw [mem_union] at ha
        rcases ha with ha | ha
        · exfalso; revert ha h'; revert a; decide
        · rw [mem_Dr, del_ge le_rfl, del_ge (by omega), zero_add, F.b a (not_lt.1 h')] at ha
          omega
    · rintro (j | j) x hx <;> simp only [hp, Sum.elim_inl, Sum.elim_inr] at hx ⊢
      · exact hx
      · rw [mem_hst_iff] at hx ⊢
        rw [del_ge (by omega), del_ge (by omega)]
        exact hx

end
end Cactus

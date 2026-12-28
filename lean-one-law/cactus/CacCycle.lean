import CacWindow

/-!
# Cycles of rows

A cycle has the root row and `n` further rows at the positions `1,…,n`. `H i` is the link between
the positions `i` and `i+1` for `i ≤ n`, and position `n+1` is again the root. The rows other than
the root are indexed by any type `J` with a bijection `pos` to `1,…,n`.
`RC n H` says that the cycle has a law that is rooted at the root row.
-/

namespace Cactus
open Finset
noncomputable section

/-- conflicts between the labels of two rows -/
abbrev Lk := L → L → Bool

/-- number of conflicts of a label of the first row -/
def dout (K : Lk) (x : L) : ℕ := #{y | K x y = true}

/-- number of conflicts of a label of the second row -/
def din (K : Lk) (y : L) : ℕ := #{x | K x y = true}

lemma dout_eq_zero {K : Lk} {x : L} : dout K x = 0 ↔ ∀ y, K x y = false := by
  simp [dout, filter_eq_empty_iff]

lemma din_eq_zero {K : Lk} {y : L} : din K y = 0 ↔ ∀ x, K x y = false := by
  simp [din, filter_eq_empty_iff]

lemma dout_mono {K K' : Lk} {x : L} (h : ∀ y, K x y = true → K' x y = true) :
    dout K x ≤ dout K' x := card_le_card fun y => by simpa using h y

lemma din_mono {K K' : Lk} {y : L} (h : ∀ x, K x y = true → K' x y = true) :
    din K y ≤ din K' y := card_le_card fun x => by simpa using h x

/-- hosts of the row at position `i` -/
def hst (H : ℕ → Lk) (i : ℕ) : Finset L :=
  {x | (∀ y, H (i - 1) y x = false) ∧ ∀ y, H i x y = false}

lemma mem_hst {H : ℕ → Lk} {i : ℕ} {x : L} :
    x ∈ hst H i ↔ (∀ y, H (i - 1) y x = false) ∧ ∀ y, H i x y = false := by simp [hst]

/-- labels of the root with two conflicts -/
def Dr (n : ℕ) (H : ℕ → Lk) : Finset L := {a | 2 ≤ dout (H 0) a + din (H n) a}

lemma mem_Dr {n : ℕ} {H : ℕ → Lk} {a : L} : a ∈ Dr n H ↔ 2 ≤ dout (H 0) a + din (H n) a := by
  simp [Dr]

variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]

/-- no conflict among the rows at the positions `1,…,n`, with the label `a` of the row before
them and the label `c` of the row after them -/
structure Legal {J : Type*} (pos : J → ℕ) (n : ℕ) (H : ℕ → Lk) (a c : L) (z : J → L) : Prop where
  first : ∀ j, pos j = 1 → H 0 a (z j) = false
  step : ∀ j j', pos j' = pos j + 1 → H (pos j) (z j) (z j') = false
  last : ∀ j, pos j = n → H n (z j) c = false

/-- `pos` is a bijection to `1,…,n` -/
structure Enu {J : Type*} (pos : J → ℕ) (n : ℕ) : Prop where
  inj : Function.Injective pos
  one : ∀ j, 1 ≤ pos j
  le : ∀ j, pos j ≤ n
  surj : ∀ i, 1 ≤ i → i ≤ n → ∃ j, pos j = i

/-- the cycle has a law that is rooted at the root row -/
def RCp (pos : J → ℕ) (n : ℕ) (H : ℕ → Lk) : Prop :=
  ∃ κ : L → (J → L) → ℝ, IsKer κ ∧ (∀ a z, κ a z ≠ 0 → Legal pos n H a a z) ∧
    Rtd κ (fun j => hst H (pos j)) (Dr n H)

/-- standard positions -/
def ps (n : ℕ) (j : Fin n) : ℕ := j + 1

lemma enu_ps (n : ℕ) : Enu (ps n) n :=
  ⟨fun i j h => by unfold ps at h; exact Fin.ext (by omega), fun j => by unfold ps; omega,
    fun j => by unfold ps; omega, fun i h1 h2 => ⟨⟨i - 1, by omega⟩, by unfold ps; simp; omega⟩⟩

def RC (n : ℕ) (H : ℕ → Lk) : Prop := RCp (ps n) n H

lemma RCp.move {pos : J → ℕ} {pos' : T → ℕ} {n : ℕ} {H : ℕ → Lk} (e : Enu pos n) (e' : Enu pos' n)
    (h : RCp pos n H) : RCp pos' n H := by
  choose f hf using fun j => e'.surj (pos j) (e.one j) (e.le j)
  have fi : Function.Injective f := fun i j h => e.inj (by rw [← hf, ← hf, h])
  have fs : Function.Surjective f := fun t => by
    obtain ⟨j, hj⟩ := e.surj (pos' t) (e'.one t) (e'.le t)
    exact ⟨j, e'.inj (by rw [hf, hj])⟩
  set g : J ≃ T := Equiv.ofBijective f ⟨fi, fs⟩ with hg
  have hp : ∀ t, pos (g.symm t) = pos' t := fun t => by
    rw [← hf]; congr 1; exact g.apply_symm_apply t
  have hp' : ∀ j, pos' (g j) = pos j := hf
  obtain ⟨κ, k1, k2, k3⟩ := h
  refine ⟨_, k1.equiv g, fun a z hz => ?_, ?_⟩
  · have l := k2 a _ hz
    refine ⟨fun t ht => ?_, fun t t' ht => ?_, fun t ht => ?_⟩
    · have := l.first (g.symm t) (by rw [hp, ht])
      beta_reduce at this
      rwa [g.apply_symm_apply] at this
    · have := l.step (g.symm t) (g.symm t') (by rw [hp, hp, ht])
      beta_reduce at this
      rwa [g.apply_symm_apply, g.apply_symm_apply, hp] at this
    · have := l.last (g.symm t) (by rw [hp, ht])
      beta_reduce at this
      rwa [g.apply_symm_apply] at this
  · have := Rtd.equiv g k3
    simp only [hp] at this
    exact this

/-- fewer conflicts, no new hosts, and no label of the root loses its second conflict -/
lemma RC.mono {n : ℕ} {H H' : ℕ → Lk} (h : RC n H')
    (h1 : ∀ i ≤ n, ∀ a b, H i a b = true → H' i a b = true)
    (h2 : ∀ i, 1 ≤ i → i ≤ n → hst H i ⊆ hst H' i) (h3 : Dr n H' ⊆ Dr n H) : RC n H := by
  obtain ⟨κ, k1, k2, k3⟩ := h
  have f : ∀ i ≤ n, ∀ a b, H' i a b = false → H i a b = false := fun i hi a b h => by
    cases e : H i a b
    · rfl
    · rw [h1 i hi a b e] at h; exact h
  refine ⟨κ, k1, fun a z hz => ?_, k3.mono (fun j => h2 _ ((enu_ps n).one j) ((enu_ps n).le j)) h3⟩
  have l := k2 a z hz
  exact ⟨fun j hj => f 0 (by omega) _ _ (l.first j hj),
    fun j j' hj => f _ ((enu_ps n).le j) _ _ (l.step j j' hj), fun j hj => f n le_rfl _ _ (l.last j hj)⟩

/-- the links that matter -/
lemma RC.congr {n : ℕ} {H H' : ℕ → Lk} (h : RC n H') (e : ∀ i ≤ n, H i = H' i) : RC n H := by
  refine h.mono (fun i hi a b h => by rwa [← e i hi]) (fun i h1 hi x hx => ?_) fun a ha => ?_
  · rw [mem_hst] at hx ⊢
    rwa [← e i hi, ← e (i - 1) (by omega)]
  · rw [mem_Dr] at ha ⊢
    rwa [e 0 (by omega), e n le_rfl]

/-! ### Windows -/

/-- The rows at the positions `1,…,k` are removable with the new conflicts `M`. -/
def Rem (k : ℕ) (W : ℕ → Lk) (M : Lk) : Prop :=
  (∃ a c, M a c = true) ∧ (∀ a, dout M a ≤ dout (W 0) a) ∧ (∀ c, din M c ≤ din (W k) c) ∧
    ∀ σ : Equiv.Perm L, (∀ a, M a (σ a) = false) → ∃ Q : L → (Fin k → L) → ℝ,
      Fam (fun t => hst W (ps k t)) Q ∧ ∀ a z, Q a z ≠ 0 → Legal (ps k) k W a (σ a) z

/-- `k` rows after the position `i` are replaced by the conflicts `M` -/
def rep (H : ℕ → Lk) (i k : ℕ) (M : Lk) (j : ℕ) : Lk :=
  if j < i then H j else if j = i then M else H (j + k)

lemma rep_lt {H : ℕ → Lk} {i k : ℕ} {M : Lk} {j : ℕ} (h : j < i) : rep H i k M j = H j :=
  ite_eq_left h

lemma rep_self {H : ℕ → Lk} {i k : ℕ} {M : Lk} : rep H i k M i = M := by simp [rep]

lemma rep_gt {H : ℕ → Lk} {i k : ℕ} {M : Lk} {j : ℕ} (h : i < j) :
    rep H i k M j = H (j + k) := by
  unfold rep; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem RC.window {n i k : ℕ} {H : ℕ → Lk} {M : Lk} (hn : 1 ≤ n) (hi : i ≤ n) (hk : 1 ≤ k)
    (hR : Rem k (fun t => H (i + t)) M) (h : RC n (rep H i k M)) : RC (n + k) H := by
  obtain ⟨_, hM1, hM2, F⟩ := hR
  obtain ⟨κ, k1, k2, k3⟩ := h
  -- labels of the rows next to the window
  set u : L → (Fin n → L) → L := fun a z => if h : i = 0 then a else z ⟨i - 1, by omega⟩ with hu
  set v : L → (Fin n → L) → L := fun a z => if h : i = n then a else z ⟨i, by omega⟩ with hv
  have rt : ∀ x, ∑ a, ∑ z, (if a = x then κ a z else 0) = 1 := fun x => by
    rw [sum_eq_single x (fun a _ ha => by simp [ha]) (fun h => absurd (mem_univ x) h)]
    simp [k1.one x]
  have uu : ∀ x, ∑ a, ∑ z, (if u a z = x then κ a z else 0) = 1 := fun x => by
    by_cases h : i = 0
    · simp only [hu, h, dite_true]; exact rt x
    · simp only [hu, h, dite_false]; exact k3.uniform k1 _ x
  have uv : ∀ x, ∑ a, ∑ z, (if v a z = x then κ a z else 0) = 1 := fun x => by
    by_cases h : i = n
    · simp only [hv, h, dite_true]; exact rt x
    · simp only [hv, h, dite_false]; exact k3.uniform k1 _ x
  have av : ∀ a z, κ a z ≠ 0 → M (u a z) (v a z) = false := by
    intro a z hz
    have l := k2 a z hz
    by_cases h0 : i = 0
    · subst h0
      have := l.first ⟨0, by omega⟩ (by simp [ps])
      rw [rep_self] at this
      simp only [hu, hv, dite_true]
      rwa [dite_eq_right (by omega)]
    · by_cases h1 : i = n
      · subst h1
        have := l.last ⟨i - 1, by omega⟩ (by simp [ps]; omega)
        rw [rep_self] at this
        simp only [hu, hv, dite_true]
        rwa [dite_eq_right h0]
      · have := l.step ⟨i - 1, by omega⟩ ⟨i, by omega⟩ (by simp [ps]; omega)
        have e : ps n ⟨i - 1, by omega⟩ = i := by simp [ps]; omega
        rw [e, rep_self] at this
        simpa only [hu, hv, h0, h1, dite_false] using this
  obtain ⟨θ, θ0, θ1, θL, c1, c2⟩ := exists_theta k1 uu uv av
    (G := fun x y w => Legal (ps k) k (fun t => H (i + t)) x y w) F
  set P : Fin n ⊕ Fin k → ℕ := Sum.elim (fun j => if (j : ℕ) + 1 ≤ i then j + 1 else j + 1 + k)
    (fun t => i + t + 1) with hP
  have eP : Enu P (n + k) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (j | t) (j' | t') h <;> simp only [hP, Sum.elim_inl, Sum.elim_inr] at h
      · congr 1; apply Fin.ext; split_ifs at h <;> omega
      · exfalso; have := t'.2; split_ifs at h <;> omega
      · exfalso; have := t.2; split_ifs at h <;> omega
      · congr 1; apply Fin.ext; omega
    · rintro (j | t) <;> simp only [hP, Sum.elim_inl, Sum.elim_inr]
      · split_ifs <;> omega
      · omega
    · rintro (j | t) <;> simp only [hP, Sum.elim_inl, Sum.elim_inr]
      · have := j.2; split_ifs <;> omega
      · have := t.2; omega
    · intro x x1 x2
      by_cases h1 : x ≤ i
      · exact ⟨.inl ⟨x - 1, by omega⟩, by
          simp only [hP, Sum.elim_inl]; rw [ite_eq_left (by omega)]; omega⟩
      · by_cases h2 : x ≤ i + k
        · exact ⟨.inr ⟨x - i - 1, by omega⟩, by simp only [hP, Sum.elim_inr]; omega⟩
        · exact ⟨.inl ⟨x - k - 1, by omega⟩, by
            simp only [hP, Sum.elim_inl]; rw [ite_eq_right (by omega)]; omega⟩
  refine RCp.move eP (enu_ps _) ⟨ext κ θ, k1.ext θ0 θ1, fun a z hz => ?_, ?_⟩
  · have hz1 := left_ne_zero_of_mul hz
    have l := k2 a _ hz1
    have w := θL a _ _ hz1 (right_ne_zero_of_mul hz)
    refine ⟨?_, ?_, ?_⟩
    · rintro (j | t) h <;> simp only [hP, Sum.elim_inl, Sum.elim_inr] at h
      · have h1 : (j : ℕ) = 0 ∧ 1 ≤ i := by split_ifs at h <;> omega
        have := l.first j (by simp [ps, h1.1])
        rwa [rep_lt (by omega)] at this
      · have := w.first t (by simp only [ps]; omega)
        have h0 : i = 0 := by omega
        simp only [hu, h0, dite_true] at this
        simpa using this
    · rintro (j | t) (j' | t') h <;> simp only [hP, Sum.elim_inl, Sum.elim_inr] at h ⊢
      · have hj : (j' : ℕ) = j + 1 := by split_ifs at h <;> omega
        have := l.step j j' (by simp only [ps]; omega)
        by_cases h1 : (j : ℕ) + 1 ≤ i
        · rw [ite_eq_left h1] at h ⊢
          have h2 : (j : ℕ) + 1 < i := by split_ifs at h <;> omega
          rwa [rep_lt (show ps n j < i from h2)] at this
        · rw [ite_eq_right h1]
          rwa [rep_gt (show i < ps n j by unfold ps; omega)] at this
      · have := t'.2
        have h1 : (j : ℕ) + 1 = i ∧ (t' : ℕ) = 0 := by split_ifs at h <;> omega
        have := w.first t' (by simp [ps, h1.2])
        rw [ite_eq_left (by omega), h1.1]
        have h0 : i ≠ 0 := by omega
        simp only [hu, h0, dite_false, add_zero] at this
        have e : (⟨i - 1, by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
        rwa [e] at this
      · have := t.2
        have h1 : (j' : ℕ) = i ∧ (t : ℕ) + 1 = k := by split_ifs at h <;> omega
        have := w.last t (by simp [ps, h1.2])
        have h0 : i ≠ n := by have := j'.2; omega
        simp only [hv, h0, dite_false] at this
        have e : (⟨i, by omega⟩ : Fin n) = j' := Fin.ext (by simp; omega)
        rw [e] at this
        rwa [add_assoc, h1.2]
      · have := w.step t t' (by simp only [ps]; omega)
        simpa only [ps, ← add_assoc] using this
    · rintro (j | t) h <;> simp only [hP, Sum.elim_inl, Sum.elim_inr] at h
      · have := j.2
        have h1 : (j : ℕ) + 1 = n ∧ i < n := by split_ifs at h <;> omega
        have := l.last j (by simp [ps, h1.1])
        rwa [rep_gt h1.2] at this
      · have := t.2
        have h1 : i = n ∧ (t : ℕ) + 1 = k := by omega
        have := w.last t (by simp [ps, h1.2])
        simp only [hv, h1.1, dite_true] at this
        exact this
  · refine (Rtd.extend k1 θ0 θ1 k3 c1 c2).mono ?_ ?_
    · rintro (j | t) x hx <;> simp only [hP, Sum.elim_inl, Sum.elim_inr] at hx ⊢ <;>
        rw [mem_hst] at hx ⊢
      · have e1 : ps n j - 1 = j := by simp [ps]
        rw [e1]
        by_cases h1 : (j : ℕ) + 1 ≤ i
        · rw [ite_eq_left h1, Nat.add_sub_cancel] at hx
          rw [rep_lt (show (j : ℕ) < i by omega)]
          refine ⟨hx.1, ?_⟩
          by_cases h2 : (j : ℕ) + 1 < i
          · rw [rep_lt (show ps n j < i from h2)]; exact hx.2
          · have h3 : ps n j = i := by unfold ps; omega
            rw [h3, rep_self, ← dout_eq_zero]
            have := hM1 x
            beta_reduce at this
            rw [add_zero, ← h3, show ps n j = (j : ℕ) + 1 from rfl, dout_eq_zero.2 hx.2] at this
            omega
        · rw [ite_eq_right h1] at hx
          have e : (j : ℕ) + 1 + k - 1 = j + k := by omega
          rw [e] at hx
          refine ⟨?_, ?_⟩
          · by_cases h2 : (j : ℕ) = i
            · rw [h2, rep_self, ← din_eq_zero]
              have := hM2 x
              beta_reduce at this
              rw [← h2, din_eq_zero.2 hx.1] at this
              omega
            · rw [rep_gt (by omega)]; exact hx.1
          · rw [rep_gt (show i < ps n j by unfold ps; omega)]; exact hx.2
      · simpa only [ps, Nat.add_sub_cancel, ← add_assoc] using hx
    · intro a ha
      rw [mem_Dr] at ha ⊢
      refine ha.trans (add_le_add ?_ ?_)
      · by_cases h1 : i = 0
        · subst h1; rw [rep_self]; simpa using hM1 a
        · rw [rep_lt (by omega)]
      · by_cases h1 : i = n
        · subst h1; rw [rep_self]; simpa using hM2 a
        · rw [rep_gt (by omega)]

end
end Cactus

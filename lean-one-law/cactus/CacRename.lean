import CacCycle

/-!
# Renaming labels, reversing cycles and windows
-/

namespace Cactus
open Finset
noncomputable section

variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]

lemma Wt.perm {H H' : Finset L} {w : L → ℝ} (h : Wt H w) (π : Equiv.Perm L)
    (hH : ∀ x, π x ∈ H → x ∈ H') : Wt H' fun x => w (π x) := by
  obtain ⟨h0, σ, β, s0, s1, b, z, s, le⟩ := h
  exact ⟨fun a => h0 _, σ, fun x => β (π x), s0, s1, fun a => b _,
    fun a ha => z _ fun h => ha (hH a h), by rwa [Equiv.sum_comp π β], fun a => le _⟩

/-- renamed weights -/
def kp (π : J → Equiv.Perm L) (k : J → Option (L → ℝ)) (j : J) : Option (L → ℝ) :=
  (k j).map fun w x => w ((π j).symm x)

lemma ker_map (o : Option (L → ℝ)) (π : Equiv.Perm L) (a b : L) :
    ker (o.map fun w x => w (π.symm x)) (π a) (π b) = ker o a b := by
  cases o <;> simp [ker]

omit [DecidableEq J] in
lemma Kr_kp (π : J → Equiv.Perm L) (k : J → Option (L → ℝ)) (z z' : J → L) :
    Kr (kp π k) (fun j => π j (z j)) (fun j => π j (z' j)) = Kr k z z' :=
  prod_congr rfl fun j _ => ker_map (k j) (π j) (z j) (z' j)

/-- renaming all rows of a word -/
def wp (π : J → Equiv.Perm L) : (J → L) ≃ (J → L) := Equiv.piCongrRight π

lemma qf_kp (π : J → Equiv.Perm L) (k : J → Option (L → ℝ)) (f : (J → L) → ℝ) :
    qf (Kr k) (fun z => f fun j => π j (z j)) = qf (Kr (kp π k)) f := by
  refine Eq.trans ?_ (qf_equiv (wp π) (Kr (kp π k)) f)
  congr 1
  funext z z'
  exact (Kr_kp π k z z').symm

omit [Fintype J] [DecidableEq J] in
lemma Adm.kp {π : J → Equiv.Perm L} {h h' : J → Finset L} {k : J → Option (L → ℝ)}
    (hk : Adm h' k) (hh : ∀ j x, x ∈ h' j → π j x ∈ h j) : Adm h (kp π k) := by
  intro j w e
  unfold Cactus.kp at e
  rw [Option.map_eq_some_iff] at e
  obtain ⟨v, hv, rfl⟩ := e
  exact (hk j v hv).perm _ fun x hx => by have := hh j _ hx; rwa [Equiv.apply_symm_apply] at this

omit [Fintype J] [DecidableEq J] in
lemma Ne.kp {π : J → Equiv.Perm L} {k : J → Option (L → ℝ)} (h : Ne k) : Ne (kp π k) := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, by unfold Cactus.kp; simpa using hj⟩

/-- the law with renamed labels -/
def kn (κ : L → (J → L) → ℝ) (ρ : Equiv.Perm L) (π : J → Equiv.Perm L) (a : L) (z : J → L) : ℝ :=
  κ (ρ a) fun j => π j (z j)

lemma IsKer.kn {κ : L → (J → L) → ℝ} (h : IsKer κ) (ρ : Equiv.Perm L) (π : J → Equiv.Perm L) :
    IsKer (kn κ ρ π) :=
  ⟨fun a z => h.nn _ _, fun a => by rw [← h.one (ρ a)]; exact Equiv.sum_comp (wp π) (κ (ρ a))⟩

lemma N_kn (κ : L → (J → L) → ℝ) (ρ : Equiv.Perm L) (π : J → Equiv.Perm L)
    (k : J → Option (L → ℝ)) (p : L → ℝ) :
    N (kn κ ρ π) k p = N κ (kp π k) fun a => p (ρ.symm a) := by
  unfold N
  rw [← qf_kp]
  congr 1
  funext z
  unfold push kn
  rw [← Equiv.sum_comp ρ fun a => p (ρ.symm a) * κ a fun j => π j (z j)]
  simp

lemma Rtd.kn {κ : L → (J → L) → ℝ} {h h' : J → Finset L} {D D' : Finset L} (H : Rtd κ h D)
    (ρ : Equiv.Perm L) (π : J → Equiv.Perm L) (hh : ∀ j x, x ∈ h' j → π j x ∈ h j)
    (hD : ∀ a, ρ a ∈ D → a ∈ D') : Rtd (kn κ ρ π) h' D' := by
  intro k hk ne
  obtain ⟨⟨r1, t, V, t0, t1, hV, le⟩, r2⟩ := H _ (hk.kp hh) ne.kp
  refine ⟨⟨?_, t, fun a => V (ρ a), t0, t1, hV.perm ρ hD, fun p hp => ?_⟩, ?_⟩
  · have := r1.perm ρ hD
    convert this using 2 with a
    rw [N_kn]
    congr 1
    funext b
    simp [u1, Equiv.symm_apply_eq]
  · rw [N_kn]
    refine (le _ fun a => hp _).trans (le_of_eq ?_)
    rw [qf_some, qf_some, qf_none, qf_none, Equiv.sum_comp ρ.symm p,
      ← Equiv.sum_comp ρ fun a => V a * p (ρ.symm a) ^ 2]
    simp
  · rw [N_kn]; exact r2

lemma Fam.kn {κ : L → (T → L) → ℝ} {h h' : T → Finset L} (H : Fam h κ)
    (ρ : Equiv.Perm L) (π : T → Equiv.Perm L) (hh : ∀ j x, x ∈ h' j → π j x ∈ h j) :
    Fam h' (kn κ ρ π) := by
  refine ⟨H.1.kn ρ π, fun k hk ne => ?_⟩
  obtain ⟨r1, r2⟩ := H.2 _ (hk.kp hh) ne.kp
  refine ⟨fun a => ?_, ?_⟩
  · have := qf_kp π k (κ (ρ a)); exact this.trans_le (r1 _)
  · refine le_trans (le_of_eq ?_) r2
    rw [← qf_kp]
    congr 1
    funext z
    exact Equiv.sum_comp ρ fun a => κ a fun j => π j (z j)

lemma Fam.equiv (e : J ≃ T) {κ : L → (J → L) → ℝ} {h : J → Finset L} (H : Fam h κ) :
    Fam (fun t => h (e.symm t)) (fun a (z : T → L) => κ a fun j => z (e j)) := by
  refine ⟨H.1.equiv e, fun k hk ne => ?_⟩
  have key : ∀ f : (J → L) → ℝ, qf (Kr k) (fun z => f fun j => z (e j))
      = qf (Kr fun j => k (e j)) f := by
    intro f
    rw [← qf_equiv (e.arrowCongr (Equiv.refl L))]
    congr 1
    · funext z z'
      unfold Kr
      rw [← Equiv.prod_comp e]
      simp [Equiv.arrowCongr]
    · funext z
      simp [Equiv.arrowCongr]
  obtain ⟨r1, r2⟩ := H.2 (fun j => k (e j))
    (fun j w hw => by have := hk _ w hw; beta_reduce at this; rwa [e.symm_apply_apply] at this)
    (by obtain ⟨t, ht⟩ := ne; exact ⟨e.symm t, by beta_reduce; rwa [e.apply_symm_apply]⟩)
  exact ⟨fun a => (key _).trans_le (r1 a), (key fun z => ∑ a, κ a z).trans_le r2⟩

/-! ### Cycles -/

/-- renamed links -/
def rn (π : ℕ → Equiv.Perm L) (H : ℕ → Lk) (i : ℕ) : Lk := fun a b => H i (π i a) (π (i + 1) b)

/-- reversed links -/
def rv (n : ℕ) (H : ℕ → Lk) (i : ℕ) : Lk := fun a b => H (n - i) b a

lemma dout_rn (π : ℕ → Equiv.Perm L) (H : ℕ → Lk) (i : ℕ) (a : L) :
    dout (rn π H i) a = dout (H i) (π i a) := by
  refine card_bij (fun y _ => π (i + 1) y) (fun y hy => ?_) (fun y _ y' _ h => (π _).injective h)
    fun y hy => ⟨(π (i + 1)).symm y, ?_, by simp⟩
  · rw [mem_filter] at hy ⊢; exact ⟨mem_univ _, hy.2⟩
  · rw [mem_filter] at hy ⊢; exact ⟨mem_univ _, by unfold rn; simpa using hy.2⟩

lemma din_rn (π : ℕ → Equiv.Perm L) (H : ℕ → Lk) (i : ℕ) (b : L) :
    din (rn π H i) b = din (H i) (π (i + 1) b) := by
  refine card_bij (fun y _ => π i y) (fun y hy => ?_) (fun y _ y' _ h => (π _).injective h)
    fun y hy => ⟨(π i).symm y, ?_, by simp⟩
  · rw [mem_filter] at hy ⊢; exact ⟨mem_univ _, hy.2⟩
  · rw [mem_filter] at hy ⊢; exact ⟨mem_univ _, by unfold rn; simpa using hy.2⟩

lemma mem_hst_iff {H : ℕ → Lk} {i : ℕ} {x : L} :
    x ∈ hst H i ↔ din (H (i - 1)) x = 0 ∧ dout (H i) x = 0 := by
  rw [mem_hst, din_eq_zero, dout_eq_zero]

lemma mem_hst_rn {π : ℕ → Equiv.Perm L} {H : ℕ → Lk} {i : ℕ} (hi : 1 ≤ i) {x : L} :
    x ∈ hst (rn π H) i ↔ π i x ∈ hst H i := by
  rw [mem_hst_iff, mem_hst_iff, din_rn, dout_rn, Nat.sub_add_cancel hi]

omit [Fintype J] [DecidableEq J] in
lemma Legal.rn {n : ℕ} {H : ℕ → Lk} {π : ℕ → Equiv.Perm L} {pos : J → ℕ} {a c : L} {z : J → L}
    (l : Legal pos n H (π 0 a) (π (n + 1) c) fun j => π (pos j) (z j)) :
    Legal pos n (rn π H) a c z := by
  refine ⟨fun j hj => ?_, fun j j' hj => ?_, fun j hj => ?_⟩
  · have := l.first j hj
    beta_reduce at this
    rwa [hj] at this
  · have := l.step j j' hj
    beta_reduce at this
    rwa [hj] at this
  · have := l.last j hj
    beta_reduce at this
    rwa [hj] at this

lemma RC.rn {n : ℕ} {H : ℕ → Lk} (h : RC n H) (π : ℕ → Equiv.Perm L) (e : π (n + 1) = π 0) :
    RC n (rn π H) := by
  obtain ⟨κ, k1, k2, k3⟩ := h
  refine ⟨_, k1.kn (π 0) fun j => π (ps n j), fun a z hz => ?_, k3.kn _ _ (fun j x hx => ?_) ?_⟩
  · have := k2 _ _ hz
    refine Legal.rn ?_
    rw [e]; exact this
  · exact (mem_hst_rn ((enu_ps n).one j)).1 hx
  · intro a ha
    rw [mem_Dr] at ha ⊢
    rwa [dout_rn, din_rn, e]

lemma rn_rn (π π' : ℕ → Equiv.Perm L) (H : ℕ → Lk) :
    rn π (rn π' H) = rn (fun i => π' i * π i) H := rfl

lemma rn_inv (π : ℕ → Equiv.Perm L) (H : ℕ → Lk) : rn (fun i => (π i)⁻¹) (rn π H) = H := by
  funext i a b; simp [rn]

lemma RC.of_rn {n : ℕ} {H : ℕ → Lk} (π : ℕ → Equiv.Perm L) (e : π (n + 1) = π 0)
    (h : RC n (Cactus.rn π H)) : RC n H := by
  have := h.rn (fun i => (π i)⁻¹) (by rw [e])
  rwa [rn_inv] at this

lemma rv_rv {n i : ℕ} (H : ℕ → Lk) (hi : i ≤ n) : rv n (rv n H) i = H i := by
  funext a b; unfold rv; rw [Nat.sub_sub_self hi]

lemma dout_rv (n : ℕ) (H : ℕ → Lk) (i : ℕ) (a : L) : dout (rv n H i) a = din (H (n - i)) a := rfl
lemma din_rv (n : ℕ) (H : ℕ → Lk) (i : ℕ) (a : L) : din (rv n H i) a = dout (H (n - i)) a := rfl

/-- positions in the reversed order -/
def pr (n : ℕ) (j : Fin n) : ℕ := n - j

lemma enu_pr (n : ℕ) : Enu (pr n) n :=
  ⟨fun i j h => by unfold pr at h; exact Fin.ext (by omega), fun j => by unfold pr; omega,
    fun j => by unfold pr; omega, fun i h1 h2 => ⟨⟨n - i, by omega⟩, by unfold pr; simp; omega⟩⟩

lemma Legal.rv {n : ℕ} {H : ℕ → Lk} {a c : L} {z : Fin n → L} (l : Legal (pr n) n H c a z) :
    Legal (ps n) n (rv n H) a c z := by
  refine ⟨fun j hj => ?_, fun j j' hj => ?_, fun j hj => ?_⟩
  · have := l.last j (by unfold pr; unfold ps at hj; omega)
    simpa [Cactus.rv] using this
  · have := l.step j' j (by unfold pr; unfold ps at hj; omega)
    unfold Cactus.rv
    rwa [show n - ps n j = pr n j' by unfold pr; unfold ps at hj ⊢; omega]
  · have := l.first j (by unfold pr; unfold ps at hj; omega)
    simpa [Cactus.rv] using this

lemma hst_rv {n i : ℕ} (H : ℕ → Lk) (h1 : 1 ≤ i) (h2 : i ≤ n) :
    hst (rv n H) i = hst H (n + 1 - i) := by
  ext x
  rw [mem_hst_iff, mem_hst_iff, dout_rv, din_rv, and_comm,
    show n - (i - 1) = n + 1 - i by omega, show n + 1 - i - 1 = n - i by omega]

lemma RC.rv {n : ℕ} {H : ℕ → Lk} (h : RC n H) : RC n (rv n H) := by
  obtain ⟨κ, k1, k2, k3⟩ := h.move (enu_ps n) (enu_pr n)
  refine ⟨κ, k1, fun a z hz => (k2 a z hz).rv, k3.mono (fun j => ?_) fun a ha => ?_⟩
  · rw [hst_rv H ((enu_ps n).one j) ((enu_ps n).le j),
      show n + 1 - ps n j = pr n j by unfold pr ps; omega]
  · rw [mem_Dr] at ha ⊢
    rwa [dout_rv, din_rv, Nat.sub_zero, Nat.sub_self, add_comm]

lemma RC.of_rv {n : ℕ} {H : ℕ → Lk} (h : RC n (Cactus.rv n H)) : RC n H :=
  h.rv.congr fun _ hi => (rv_rv H hi).symm

/-! ### Windows -/

lemma Rem.congr {k : ℕ} {W W' : ℕ → Lk} {M : Lk} (h : Rem k W M) (e : ∀ i ≤ k, W' i = W i) :
    Rem k W' M := by
  obtain ⟨h0, h1, h2, F⟩ := h
  refine ⟨h0, fun a => by rw [e 0 (by omega)]; exact h1 a, fun a => by rw [e k le_rfl]; exact h2 a,
    fun σ hσ => ?_⟩
  obtain ⟨Q, q1, q2⟩ := F σ hσ
  refine ⟨Q, ?_, fun a z hz => ?_⟩
  · have : (fun t => hst W' (ps k t)) = fun t => hst W (ps k t) := by
      funext t
      ext x
      have := (enu_ps k).le t
      rw [mem_hst_iff, mem_hst_iff, e _ this, e (ps k t - 1) (by omega)]
    rw [this]; exact q1
  · have l := q2 a z hz
    exact ⟨fun j hj => by rw [e 0 (by omega)]; exact l.first j hj,
      fun j j' hj => by rw [e _ ((enu_ps k).le j)]; exact l.step j j' hj,
      fun j hj => by rw [e k le_rfl]; exact l.last j hj⟩

lemma Rem.rn {k : ℕ} {W : ℕ → Lk} {M : Lk} (h : Rem k W M) (π : ℕ → Equiv.Perm L) :
    Rem k (rn π W) fun a b => M (π 0 a) (π (k + 1) b) := by
  obtain ⟨⟨a₀, c₀, h0⟩, h1, h2, F⟩ := h
  have o : ∀ a, dout (fun a b => M (π 0 a) (π (k + 1) b)) a = dout M (π 0 a) := fun a =>
    dout_rn (fun i => if i = 0 then π 0 else π (k + 1)) (fun _ => M) 0 a
  have i : ∀ a, din (fun a b => M (π 0 a) (π (k + 1) b)) a = din M (π (k + 1) a) := fun a =>
    din_rn (fun i => if i = 0 then π 0 else π (k + 1)) (fun _ => M) 0 a
  refine ⟨⟨(π 0).symm a₀, (π (k + 1)).symm c₀, by simpa using h0⟩, fun a => ?_, fun a => ?_,
    fun σ hσ => ?_⟩
  · rw [o, dout_rn]; exact h1 _
  · rw [i, din_rn]; exact h2 _
  · obtain ⟨Q, q1, q2⟩ := F ((π 0).symm.trans (σ.trans (π (k + 1)))) fun a => by
      simpa using hσ ((π 0).symm a)
    refine ⟨_, q1.kn (π 0) (fun j => π (ps k j)) fun j x hx => ?_, fun a z hz => ?_⟩
    · exact (mem_hst_rn ((enu_ps k).one j)).1 hx
    · refine Legal.rn ?_
      simpa using q2 _ _ hz

/-- the reversed order of `k` rows -/
def rvE (k : ℕ) : Fin k ≃ Fin k := Fin.revPerm

lemma Rem.rv {k : ℕ} {W : ℕ → Lk} {M : Lk} (h : Rem k W M) :
    Rem k (rv k W) fun a b => M b a := by
  obtain ⟨⟨a₀, c₀, h0⟩, h1, h2, F⟩ := h
  refine ⟨⟨c₀, a₀, h0⟩, fun a => ?_, fun a => ?_, fun σ hσ => ?_⟩
  · rw [dout_rv, Nat.sub_zero]; exact h2 a
  · rw [din_rv, Nat.sub_self]; exact h1 a
  · obtain ⟨Q, q1, q2⟩ := F σ⁻¹ fun a => by simpa using hσ (σ⁻¹ a)
    have e : ∀ j, ps k (Fin.rev j) = k + 1 - ps k j := fun j => by
      unfold ps; rw [Fin.val_rev]; omega
    refine ⟨kn (fun a (z : Fin k → L) => Q a fun j => z (rvE k j)) σ fun _ => 1,
      (q1.equiv (rvE k)).kn σ _ fun j x hx => ?_, fun a z hz => Legal.rv ?_⟩
    · rw [hst_rv W ((enu_ps k).one j) ((enu_ps k).le j)] at hx
      change x ∈ hst W (ps k (Fin.rev j))
      rwa [e]
    · have l := q2 _ _ hz
      rw [show σ⁻¹ (σ a) = a from σ.symm_apply_apply a] at l
      have p : ∀ j, pr k j = ps k (Fin.rev j) := fun j => by rw [e]; unfold pr ps; omega
      refine ⟨fun j hj => ?_, fun j j' hj => ?_, fun j hj => ?_⟩
      · simpa [rvE] using l.first (Fin.rev j) (by rw [← p, hj])
      · rw [p]; simpa [rvE] using l.step (Fin.rev j) (Fin.rev j') (by rw [← p, ← p, hj])
      · simpa [rvE] using l.last (Fin.rev j) (by rw [← p, hj])

end
end Cactus

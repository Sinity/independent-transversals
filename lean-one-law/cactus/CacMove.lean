import CacGlue

/-!
# Windows and contraction, without conflicts

`Rtd.extend` is Lemma 6.4 of the paper. `weak_contract` and `Rtd.contract_root` are Lemma 6.3 for rooted
laws: a row `q` is split into two rows `r`, `s` that are joined by the K₂₂ between the labels 0, 1
of `r` and 2, 3 of `s`. The labels 2, 3 of `q` go to `r` and 0, 1 go to `s`.
-/

namespace Cactus
open Finset
noncomputable section

variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]

lemma bf_sum_le {X ι ι' : Type*} [Fintype X] [Fintype ι] [Fintype ι'] {K : X → X → ℝ} (hK : CP K)
    {c : ι → ℝ} {c' : ι' → ℝ} {f : ι → X → ℝ} {g : ι' → X → ℝ} (h0 : ∀ i, 0 ≤ c i)
    (h0' : ∀ i, 0 ≤ c' i) (h : ∀ i j, bf K (f i) (g j) ≤ 1) :
    bf K (fun x => ∑ i, c i * f i x) (fun x => ∑ i, c' i * g i x) ≤ (∑ i, c i) * ∑ i, c' i := by
  rw [bf_sum_left, sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h0 i)
  rw [bf_sum_right _ hK]
  exact sum_le_sum fun j _ => by have := mul_le_mul_of_nonneg_left (h i j) (h0' j); linarith

/-- the rows `T` get the law `θ`, which may depend on all other rows and on the root -/
def ext (κ : L → (J → L) → ℝ) (θ : L → (J → L) → (T → L) → ℝ) (a : L) (z : J ⊕ T → L) : ℝ :=
  κ a (fun j => z (.inl j)) * θ a (fun j => z (.inl j)) fun t => z (.inr t)

lemma IsKer.ext {κ : L → (J → L) → ℝ} {θ : L → (J → L) → (T → L) → ℝ} (hκ : IsKer κ)
    (θ0 : ∀ a x w, 0 ≤ θ a x w) (θ1 : ∀ a x, ∑ w, θ a x w = 1) : IsKer (ext κ θ) := by
  refine ⟨fun a z => mul_nonneg (hκ.nn _ _) (θ0 _ _ _), fun a => ?_⟩
  rw [sum_words_sum, ← hκ.one a]
  refine sum_congr rfl fun x _ => ?_
  simp only [Cactus.ext, Sum.elim_inl, Sum.elim_inr]
  rw [← mul_sum, θ1, mul_one]

/-- **Lemma 6.4** in terms of laws only -/
theorem Rtd.extend {κ : L → (J → L) → ℝ} {θ : L → (J → L) → (T → L) → ℝ} {h : J → Finset L}
    {hT : T → Finset L} {D : Finset L} (hκ : IsKer κ) (θ0 : ∀ a x w, 0 ≤ θ a x w)
    (θ1 : ∀ a x, ∑ w, θ a x w = 1) (H : Rtd κ h D)
    (c1 : ∀ k, Adm hT k → Ne k → ∀ a x b y, bf (Kr k) (θ a x) (θ b y) ≤ 1)
    (c2 : ∀ k, Adm hT k → Ne k → qf (Kr k) (fun w => ∑ a, ∑ x, κ a x * θ a x w) ≤ 8) :
    Rtd (ext κ θ) (Sum.elim h hT) D := by
  intro k hk ne
  set k₀ : J → Option (L → ℝ) := fun j => k (.inl j) with hk₀
  set k₁ : T → Option (L → ℝ) := fun t => k (.inr t) with hk₁
  have ha₀ : Adm h k₀ := fun j w e => hk (.inl j) w e
  have ha₁ : Adm hT k₁ := fun t w e => hk (.inr t) w e
  have nn : ∀ a, 0 ≤ N (ext κ θ) k (u1 a) := fun a =>
    N_nn (hκ.ext θ0 θ1).nn hk.nn (u1_nn a)
  have c1' : ∀ a x b y, bf (Kr k₁) (θ a x) (θ b y) ≤ 1 := by
    intro a x b y
    by_cases h1 : Ne k₁
    · exact c1 k₁ ha₁ h1 a x b y
    · rw [not_Ne h1]
      simp only [bf, Kr_none, one_mul]
      rw [← sum_mul_sum, θ1, θ1, one_mul]
  have le : ∀ p : L → ℝ, (∀ a, 0 ≤ p a) → N (ext κ θ) k p ≤ N κ k₀ p := by
    intro p hp
    unfold N
    rw [qf_sum]
    unfold qf bf
    simp only [Fintype.sum_prod_type]
    have hF : ∀ (x : J → L) (w : T → L), push (ext κ θ) p (Sum.elim x w)
        = ∑ a, (p a * κ a x) * θ a x w := by
      intro x w
      simp only [push, ext, Sum.elim_inl, Sum.elim_inr]
      exact sum_congr rfl fun a _ => by ring
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun x' _ => ?_
    have e : ∑ w, ∑ w', Kr k₀ x x' * Kr k₁ w w' * (push (ext κ θ) p (Sum.elim x w)
        * push (ext κ θ) p (Sum.elim x' w'))
        = Kr k₀ x x' * bf (Kr k₁) (fun w => ∑ a, (p a * κ a x) * θ a x w)
          (fun w => ∑ a, (p a * κ a x') * θ a x' w) := by
      unfold bf
      rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun w' _ => by rw [hF, hF]; ring
    refine (le_of_eq e).trans (mul_le_mul_of_nonneg_left ?_ ((cp_Kr ha₀.nn).nonneg x x'))
    exact bf_sum_le (cp_Kr ha₁.nn) (fun a => mul_nonneg (hp a) (hκ.nn a x))
      (fun a => mul_nonneg (hp a) (hκ.nn a x')) fun a b => c1' a x b x'
  by_cases h0 : Ne k₀
  · have g := H k₀ ha₀ h0
    exact ⟨g.1.of_le nn le, (le _ one4_nn).trans g.2⟩
  · have h1 : Ne k₁ := by
      obtain ⟨j | t, hj⟩ := ne
      · exact absurd ⟨j, hj⟩ h0
      · exact ⟨t, hj⟩
    refine ⟨R13.of_le_sq D nn fun p hp => ?_, ?_⟩
    · have := le p hp
      rwa [not_Ne h0, N_none hκ] at this
    · refine le_trans (le_of_eq ?_) (c2 k₁ ha₁ h1)
      unfold N
      rw [qf_sum]
      have hK0 : ∀ x x' : J → L, Kr (fun j => k (.inl j)) x x' = ∑ _i : Fin 1, (1:ℝ) * 1 := by
        intro x x'
        have : (fun j => k (.inl j)) = fun _ => none := not_Ne h0
        rw [this, Kr_none, Fin.sum_univ_one, mul_one]
      rw [qf_tensor (φ := fun (_ : Fin 1) (_ : J → L) => (1:ℝ)) hK0, Fin.sum_univ_one]
      congr 1
      funext w
      simp only [push, ext, one4, one_mul, Sum.elim_inl, Sum.elim_inr]
      exact sum_comm

/-! ### Contraction -/

/-- `w` averaged over the labels 0, 1 -/
def av01 (w : L → ℝ) : L → ℝ := ![(w 0 + w 1) / 2, (w 0 + w 1) / 2, w 2, w 3]

/-- `w` averaged over the labels 2, 3 -/
def av23 (w : L → ℝ) : L → ℝ := ![w 0, w 1, (w 2 + w 3) / 2, (w 2 + w 3) / 2]

lemma forall4 {P : L → Prop} : (∀ a, P a) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ a
    fin_cases a
    exacts [h0, h1, h2, h3]

lemma Wt.av01' {H : Finset L} {w : L → ℝ} (h : Wt H w) : Wt ({0, 1} ∪ H) (av01 w) := by
  obtain ⟨h0, σ, β, s0, s1, b, z, s, le⟩ := h
  refine ⟨?_, σ, av01 β, s0, s1, ?_, ?_, ?_, ?_⟩
  · rw [forall4]
    simp only [av01, Matrix.cons_val]
    have := h0 0; have := h0 1
    exact ⟨by linarith, by linarith, h0 2, h0 3⟩
  · rw [forall4]
    simp only [av01, Matrix.cons_val]
    have := b 0; have := b 1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, b 2, b 3⟩
  · rw [forall4]
    refine ⟨fun h => absurd (by simp) h, fun h => absurd (by simp) h, fun h => ?_, fun h => ?_⟩
    · exact z 2 fun h' => h (mem_union_right _ h')
    · exact z 3 fun h' => h (mem_union_right _ h')
  · rw [Fin.sum_univ_four] at s ⊢
    simp only [av01, Matrix.cons_val]
    linarith
  · rw [forall4]
    simp only [av01, Matrix.cons_val]
    have := le 0; have := le 1
    exact ⟨by linarith, by linarith, le 2, le 3⟩

lemma Wt.av01 {H : Finset L} {w : L → ℝ} (h : Wt H w) (hH : 0 ∉ H ∧ 1 ∉ H) :
    Wt H (Cactus.av01 w) := by
  obtain ⟨h0, σ, β, s0, s1, b, z, s, le⟩ := h
  refine ⟨?_, σ, β, s0, s1, b, z, s, ?_⟩
  · rw [forall4]
    simp only [Cactus.av01, Matrix.cons_val]
    have := h0 0; have := h0 1
    exact ⟨by linarith, by linarith, h0 2, h0 3⟩
  · rw [forall4]
    simp only [Cactus.av01, Matrix.cons_val]
    have e0 := le 0; have e1 := le 1
    rw [z 0 hH.1] at e0 ⊢; rw [z 1 hH.2] at e1 ⊢
    exact ⟨by linarith, by linarith, le 2, le 3⟩

lemma Wt.av23 {H : Finset L} {w : L → ℝ} (h : Wt H w) (hH : 2 ∉ H ∧ 3 ∉ H) :
    Wt H (Cactus.av23 w) := by
  obtain ⟨h0, σ, β, s0, s1, b, z, s, le⟩ := h
  refine ⟨?_, σ, β, s0, s1, b, z, s, ?_⟩
  · rw [forall4]
    simp only [Cactus.av23, Matrix.cons_val]
    have := h0 2; have := h0 3
    exact ⟨h0 0, h0 1, by linarith, by linarith⟩
  · rw [forall4]
    simp only [Cactus.av23, Matrix.cons_val]
    have e0 := le 2; have e1 := le 3
    rw [z 2 hH.1] at e0 ⊢; rw [z 3 hH.2] at e1 ⊢
    exact ⟨le 0, le 1, by linarith, by linarith⟩

/-- the pair of labels `x` of `r` and `y` of `s` given the label `q` of the contracted row -/
def ct (q x y : L) : ℝ :=
  if (2 ≤ q ∧ x = q ∧ 2 ≤ y) ∨ (q < 2 ∧ y = q ∧ x < 2) then 1 / 2 else 0

def ctK (q : L) (z : Unit ⊕ Unit → L) : ℝ := ct q (z (.inl ())) (z (.inr ()))

lemma ct_nn (q x y : L) : 0 ≤ ct q x y := by unfold ct; split_ifs <;> norm_num

lemma isKer_ctK : IsKer ctK := by
  refine ⟨fun a z => ct_nn _ _ _, fun a => ?_⟩
  rw [sum_words_sum]
  simp only [sum_words_unit, ctK, Sum.elim_inl, Sum.elim_inr]
  fin_cases a <;> simp [Fin.sum_univ_four, ct] <;> norm_num

lemma N_ctK (k : Unit ⊕ Unit → Option (L → ℝ)) (p : L → ℝ) :
    N ctK k p = ∑ x, ∑ y, ∑ x', ∑ y', ker (k (.inl ())) x x' * ker (k (.inr ())) y y'
      * ((∑ q, p q * ct q x y) * ∑ q, p q * ct q x' y') := by
  unfold N
  rw [qf_sum]
  unfold qf bf
  simp only [Fintype.sum_prod_type, sum_words_unit]
  simp only [Kr, univ_unique, prod_singleton]
  rfl

theorem weak_contract {hr hs H : Finset L} (h1 : 0 ∉ hr ∧ 1 ∉ hr) (h2 : 2 ∉ hs ∧ 3 ∉ hs)
    (hH : hr ∪ hs ⊆ H) : Weak ctK (Sum.elim (fun _ => hr) fun _ => hs) H := by
  have hd : Disjoint hr hs := by
    rw [disjoint_left]
    refine forall4.2 ⟨fun h => absurd h h1.1, fun h => absurd h h1.2, fun _ => h2.1, fun _ => h2.2⟩
  intro k hk ne
  have fin : ∀ V : L → ℝ, Wt (hr ∪ hs) V → (∀ p : L → ℝ, N ctK k p ≤ 2 * ∑ a, V a * p a ^ 2) →
      R3 H (N ctK k) ∧ N ctK k one4 ≤ 8 := by
    intro V hV e
    refine ⟨⟨1, V, zero_le_one, le_rfl, hV.mono hH, fun p _ => by
      rw [qf_some]; linarith [e p]⟩, (e _).trans ?_⟩
    simp only [one4, one_pow, mul_one]
    linarith [hV.sum_le]
  cases hkr : k (.inl ()) with
  | none =>
    cases hks : k (.inr ()) with
    | none =>
      exfalso
      obtain ⟨⟨⟩ | ⟨⟩, hj⟩ := ne
      · exact hj hkr
      · exact hj hks
    | some w =>
      have hw : Wt hs w := hk (.inr ()) w hks
      refine fin (av23 w) ((hw.av23 h2).mono subset_union_right) fun p => ?_
      rw [N_ctK, hkr, hks]
      simp [Fin.sum_univ_four, ct, ker, av23]
      nlinarith [mul_nonneg (hw.nonneg 2) (sq_nonneg (p 2 - p 3)),
        mul_nonneg (hw.nonneg 3) (sq_nonneg (p 2 - p 3))]
  | some v =>
    have hv : Wt hr v := hk (.inl ()) v hkr
    cases hks : k (.inr ()) with
    | none =>
      refine fin (Cactus.av01 v) ((hv.av01 h1).mono subset_union_left) fun p => ?_
      rw [N_ctK, hkr, hks]
      simp [Fin.sum_univ_four, ct, ker, Cactus.av01]
      nlinarith [mul_nonneg (hv.nonneg 0) (sq_nonneg (p 0 - p 1)),
        mul_nonneg (hv.nonneg 1) (sq_nonneg (p 0 - p 1))]
    | some w =>
      have hw : Wt hs w := hk (.inr ()) w hks
      refine fin (fun a => Cactus.av01 v a * av23 w a) ((hv.av01 h1).mul (hw.av23 h2) hd)
        fun p => ?_
      rw [N_ctK, hkr, hks]
      simp [Fin.sum_univ_four, ct, ker, av23, Cactus.av01]
      exact le_of_eq (by ring)


/-- the root is split into the root and a row `s` -/
def rootC (κ : L → (J → L) → ℝ) (a : L) (z : Unit ⊕ J → L) : ℝ :=
  ∑ q, ct q a (z (.inl ())) * κ q fun j => z (.inr j)

lemma IsKer.rootC {κ : L → (J → L) → ℝ} (h : IsKer κ) : IsKer (rootC κ) := by
  refine ⟨fun a z => sum_nonneg fun q _ => mul_nonneg (ct_nn _ _ _) (h.nn _ _), fun a => ?_⟩
  rw [sum_words_sum, sum_words_unit]
  simp only [Cactus.rootC, Sum.elim_inl, Sum.elim_inr]
  have : ∀ y, ∑ x : J → L, ∑ q, ct q a y * κ q x = ∑ q, ct q a y := fun y => by
    rw [sum_comm]
    exact sum_congr rfl fun q _ => by rw [← mul_sum, h.one, mul_one]
  simp only [this]
  fin_cases a <;> simp [Fin.sum_univ_four, ct] <;> norm_num

lemma N_rootC (κ : L → (J → L) → ℝ) {k : Unit ⊕ J → Option (L → ℝ)}
    (hk : ∀ j w, k j = some w → ∀ a, 0 ≤ w a) (p : L → ℝ) :
    N (rootC κ) k p = ∑ y, ∑ q, ∑ y', ∑ q', ker (k (.inl ())) y y'
      * bf (Kr fun j => k (.inr j)) (κ q) (κ q')
      * ((∑ a, p a * ct q a y) * ∑ a, p a * ct q' a y') := by
  have e : N (rootC κ) k p = qf (fun u u' : (Unit → L) × (J → L) =>
      Kr (fun j => k (.inl j)) u.1 u'.1 * Kr (fun j => k (.inr j)) u.2 u'.2)
      (fun u => ∑ q, (fun v : (Unit → L) × L => ∑ a, p a * ct v.2 a (v.1 ())) (u.1, q)
        * κ q u.2) := by
    unfold N
    rw [qf_sum]
    congr 1
    funext u
    simp only [push, rootC, Sum.elim_inl, Sum.elim_inr, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun a _ => by ring
  rw [e, qf_tensor_push (cp_Kr fun j w e => hk (.inl j) w e) (cp_Kr fun j w e => hk (.inr j) w e)
    κ (fun v : (Unit → L) × L => ∑ a, p a * ct v.2 a (v.1 ()))]
  unfold qf
  rw [bf]
  simp only [Fintype.sum_prod_type, sum_words_unit]
  simp only [Kr, univ_unique, prod_singleton]

/-- the vector (p₀,p₁,p₂,p₃) with the first two entries averaged -/
lemma N_rootC_none (κ : L → (J → L) → ℝ) {k : Unit ⊕ J → Option (L → ℝ)}
    (hk : ∀ j w, k j = some w → ∀ a, 0 ≤ w a) (h : k (.inl ()) = none) (p : L → ℝ) :
    N (rootC κ) k p = N κ (fun j => k (.inr j)) (av01 p) := by
  rw [N_rootC κ hk, h]
  change _ = qf _ _
  unfold push
  rw [qf_push (cp_Kr fun j w e => hk (.inr j) w e)]
  unfold qf
  rw [bf]
  simp [Fin.sum_univ_four, ct, ker, av01]
  ring

lemma sum_av01 (p : L → ℝ) : ∑ a, av01 p a = ∑ a, p a := by
  simp only [Fin.sum_univ_four, av01, Matrix.cons_val]; ring

/-- **Lemma 6.3** for rooted laws, when the root is one of the two rows of the K₂₂ -/
theorem Rtd.contract_root {κ : L → (J → L) → ℝ} {h : J → Finset L} {D D' hs : Finset L}
    (hκ : IsKer κ) (R : Rtd κ h D') (h2 : 2 ∉ hs ∧ 3 ∉ hs) (hd : Disjoint hs D')
    (hD : {0, 1} ∪ D' ⊆ D) : Rtd (rootC κ) (Sum.elim (fun _ => hs) h) D := by
  intro k hk ne
  have nn : ∀ a, 0 ≤ N (rootC κ) k (u1 a) := fun a => N_nn hκ.rootC.nn hk.nn (u1_nn a)
  set k₁ : J → Option (L → ℝ) := fun j => k (.inr j) with hk₁
  have ha₁ : Adm h k₁ := fun j w e => hk (.inr j) w e
  have cp := cp_Kr ha₁.nn
  set M : L → L → ℝ := fun q q' => bf (Kr k₁) (κ q) (κ q') with hM
  have am : ∀ q q', 2 * M q q' ≤ M q q + M q' q' := fun q q' => bf_amgm cp _ _
  have sy : ∀ q q', M q q' = M q' q := fun q q' => bf_symm cp.symm _ _
  have dg : ∀ q, M q q = N κ k₁ (u1 q) := bf_u1 κ k₁
  cases hs' : k (.inl ()) with
  | none =>
    have h1 : Ne k₁ := by
      obtain ⟨⟨⟩ | j, hj⟩ := ne
      · exact absurd hs' hj
      · exact ⟨j, hj⟩
    obtain ⟨⟨g1, t, V, t0, t1, hV, le⟩, g2⟩ := R k₁ ha₁ h1
    have e := N_rootC_none κ hk.nn hs'
    refine ⟨⟨(g1.av01'.mono hD).anti nn ?_, t, av01 V, t0, t1, hV.av01'.mono hD, fun p hp => ?_⟩, ?_⟩
    · intro a
      rw [e]
      change qf _ _ ≤ _
      unfold push
      rw [qf_push cp]
      change qf M _ ≤ _
      have : (fun a => N κ k₁ (u1 a)) = fun a => M a a := funext fun a => (dg a).symm
      rw [this]
      unfold qf bf
      have := am 0 1; have := sy 0 1
      fin_cases a <;> simp [Fin.sum_univ_four, av01, u1] <;> linarith
    · rw [e]
      refine (le _ ?_).trans ?_
      · rw [forall4]
        simp only [av01, Matrix.cons_val]
        have := hp 0; have := hp 1
        exact ⟨by linarith, by linarith, hp 2, hp 3⟩
      · rw [qf_none, qf_none, sum_av01]
        refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ t0) _
        rw [qf_some, qf_some]
        simp only [Fin.sum_univ_four, av01, Matrix.cons_val]
        nlinarith [mul_nonneg (add_nonneg (hV.nonneg 0) (hV.nonneg 1)) (sq_nonneg (p 0 - p 1))]
    · rw [e]
      have : av01 one4 = one4 := by
        funext a
        fin_cases a <;> simp [av01, one4]
      rw [this]; exact g2
  | some w =>
    have hw : Wt hs w := hk (.inl ()) w hs'
    -- the diagonal is a weight, also if no other row is in the set
    have hdiag : Wt D' fun a => M a a := by
      by_cases h1 : Ne k₁
      · have := (R k₁ ha₁ h1).1.1
        rwa [show (fun a => N κ k₁ (u1 a)) = fun a => M a a from funext fun a => (dg a).symm] at this
      · refine Wt.of_le_one _ (fun a => ?_) fun a => ?_
        · rw [dg]; exact N_nn hκ.nn ha₁.nn (u1_nn a)
        · refine le_of_eq ?_
          rw [hM]; beta_reduce; rw [not_Ne h1]; exact bf_none hκ a a
    set U : L → ℝ := av01 fun a => av23 w a * M a a with hU
    have hUw : Wt D U := (((hw.av23 h2).mul hdiag hd).av01').mono
      (union_subset (subset_union_left.trans hD) (union_subset ?_ (subset_union_right.trans hD)))
    · have e : ∀ p, N (rootC κ) k p = 2 * (w 2 * (p 2 ^ 2 * M 2 2 + 2 * (p 2 * p 3) * M 2 3
          + p 3 ^ 2 * M 3 3) / 4 + w 3 * (p 2 ^ 2 * M 2 2 + 2 * (p 2 * p 3) * M 2 3
          + p 3 ^ 2 * M 3 3) / 4 + (p 0 + p 1) ^ 2 / 4 * (w 0 * M 0 0 + w 1 * M 1 1)) := by
        intro p
        rw [N_rootC κ hk.nn, hs']
        change ∑ y, ∑ q, ∑ y', ∑ q', ker (some w) y y' * M q q' * _ = _
        simp [Fin.sum_univ_four, ct, ker]
        rw [sy 3 2]
        ring
      have le : ∀ p : L → ℝ, N (rootC κ) k p ≤ 2 * ∑ a, U a * p a ^ 2 := by
        intro p
        rw [e]
        simp only [hU, Fin.sum_univ_four, av01, av23, Matrix.cons_val]
        have m0 := mul_nonneg (hw.nonneg 0) (hdiag.nonneg 0)
        have m1 := mul_nonneg (hw.nonneg 1) (hdiag.nonneg 1)
        have q23 : 2 * (p 2 * p 3) * M 2 3 ≤ p 2 ^ 2 * M 2 2 + p 3 ^ 2 * M 3 3 := by
          have := bf_amgm cp (fun z => p 2 * κ 2 z) (fun z => p 3 * κ 3 z)
          have s1 : ∀ (c d : L), bf (Kr k₁) (fun z => p c * κ c z) (fun z => p d * κ d z)
              = p c * p d * M c d := fun c d => by
            simp only [hM, bf, mul_sum]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
          unfold qf at this
          rw [s1, s1, s1] at this
          linarith
        nlinarith [mul_nonneg (add_nonneg m0 m1) (sq_nonneg (p 0 - p 1)),
          mul_le_mul_of_nonneg_left q23 (hw.nonneg 2), mul_le_mul_of_nonneg_left q23 (hw.nonneg 3)]
      refine ⟨⟨hUw.anti nn fun a => ?_, 1, U, zero_le_one, le_rfl, hUw, fun p _ => by
        rw [qf_some]; linarith [le p]⟩, (le _).trans ?_⟩
      · rw [e]
        simp only [hU]
        fin_cases a <;> simp [av01, av23, u1] <;> linarith
      · simp only [one4, one_pow, mul_one]
        linarith [hUw.sum_le]
    · refine forall4.2 ⟨fun _ => hD (by simp), fun _ => hD (by simp), fun h => absurd h h2.1,
        fun h => absurd h h2.2⟩

end
end Cactus

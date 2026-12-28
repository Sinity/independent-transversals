import CacRoot

/-!
# Gluing, windows and contraction
-/

namespace Cactus
open Finset
noncomputable section

variable {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]

lemma ker_mul_diag (w : L → ℝ) (K : L → L → ℝ) (p : L → ℝ) :
    qf (fun a b => ker (some w) a b * K a b) p = 2 * ∑ a, w a * K a a * p a ^ 2 := by
  unfold qf bf
  simp only [ker, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-- the form of `x ↦ p(a) κ a x` with a row kernel at the root -/
lemma qf_root (κ : L → (J → L) → ℝ) (k : J → Option (L → ℝ)) (R : L → L → ℝ) (p : L → ℝ) :
    qf (fun u u' : (J → L) × L => Kr k u.1 u'.1 * R u.2 u'.2) (fun u => p u.2 * κ u.2 u.1)
      = qf (fun a b => R a b * bf (Kr k) (κ a) (κ b)) p := by
  unfold qf bf
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  calc ∑ x, ∑ x', ∑ b, Kr k x x' * R a b * (p a * κ a x * (p b * κ b x'))
      = ∑ x, ∑ b, ∑ x', Kr k x x' * R a b * (p a * κ a x * (p b * κ b x')) :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ b, ∑ x, ∑ x', Kr k x x' * R a b * (p a * κ a x * (p b * κ b x')) := sum_comm
    _ = _ := by
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun x' _ => by ring

lemma bf_none {κ : L → (J → L) → ℝ} (h : IsKer κ) (a b : L) :
    bf (Kr fun _ => none) (κ a) (κ b) = 1 := by
  simp only [bf, Kr_none, one_mul]
  rw [← sum_mul_sum, h.one, h.one, one_mul]

lemma bf_u1 (κ : L → (J → L) → ℝ) (k : J → Option (L → ℝ)) (a : L) :
    bf (Kr k) (κ a) (κ a) = N κ k (u1 a) := by
  unfold N; rw [push_u1]; rfl

/-! ### A piece that hangs on a row -/

/-- the row itself together with the rows that hang on it -/
def hang (κ : L → (T → L) → ℝ) (q : L) (z : Unit ⊕ T → L) : ℝ :=
  if z (.inl ()) = q then κ q fun t => z (.inr t) else 0

lemma IsKer.hang {κ : L → (T → L) → ℝ} (h : IsKer κ) : IsKer (hang κ) := by
  refine ⟨fun a z => by unfold Cactus.hang; split_ifs; exacts [h.nn _ _, le_rfl], fun a => ?_⟩
  rw [sum_words_sum, sum_words_unit]
  simp only [Cactus.hang, Sum.elim_inl, Sum.elim_inr]
  rw [sum_eq_single a (fun b _ hb => by simp [hb]) (fun h => absurd (mem_univ a) h)]
  simp [h.one a]

/-- the row `ker o` times the form of the rest -/
lemma N_hang (κ : L → (T → L) → ℝ) (k : Unit ⊕ T → Option (L → ℝ)) (p : L → ℝ) :
    N (hang κ) k p = qf (fun a b => ker (k (.inl ())) a b
      * bf (Kr fun t => k (.inr t)) (κ a) (κ b)) p := by
  rw [← qf_root κ (fun t => k (.inr t)) (ker (k (.inl ()))) p]
  unfold N
  rw [qf_sum, ← qf_equiv ((Equiv.prodComm (T → L) L).trans
    ((Equiv.funUnique Unit L).symm.prodCongr (Equiv.refl (T → L))))]
  congr 1
  · funext u u'
    rw [mul_comm]
    congr 1
    simp [Kr, Equiv.prodCongr]
  · funext u
    simp [push, hang, Equiv.prodCongr]

/-- R1 and (18) of the paper: what hangs on a row uses only the labels with two conflicts. -/
theorem Rtd.weak_hang {κ : L → (T → L) → ℝ} {h : T → Finset L} {D H : Finset L} (hκ : IsKer κ)
    (R : Rtd κ h D) (hd : Disjoint H D) : Weak (hang κ) (Sum.elim (fun _ => H) h) (H ∪ D) := by
  intro k hk ne
  set k₁ : T → Option (L → ℝ) := fun t => k (.inr t) with hk₁
  have ha₁ : Adm h k₁ := fun t w e => hk (.inr t) w e
  have hK := bf_u1 κ k₁
  have fin : ∀ V : L → ℝ, Wt (H ∪ D) V → (∀ p, N (hang κ) k p = 2 * ∑ a, V a * p a ^ 2) →
      R3 (H ∪ D) (N (hang κ) k) ∧ N (hang κ) k one4 ≤ 8 := by
    intro V hV e
    refine ⟨⟨1, V, zero_le_one, le_rfl, hV, fun p _ => by rw [e, qf_some]; linarith⟩, ?_⟩
    rw [e]
    simp only [one4, one_pow, mul_one]
    linarith [hV.sum_le]
  by_cases h1 : Ne k₁
  · have g := R k₁ ha₁ h1
    cases hu : k (.inl ()) with
    | none =>
      have e : N (hang κ) k = N κ k₁ := by
        funext p
        rw [N_hang, hu]
        simp only [ker, one_mul]
        exact (qf_push (cp_Kr ha₁.nn) κ p).symm
      rw [e]
      exact ⟨g.1.2.mono subset_union_right, g.2⟩
    | some w =>
      have hw : Wt H w := hk (.inl ()) w hu
      refine fin (fun a => w a * N κ k₁ (u1 a)) (hw.mul g.1.1 hd) fun p => ?_
      rw [N_hang, hu, ker_mul_diag]
      simp only [← hK]; rfl
  · cases hu : k (.inl ()) with
    | none =>
      exfalso
      obtain ⟨j | t, hj⟩ := ne
      · exact hj hu
      · exact h1 ⟨t, hj⟩
    | some w =>
      have hw : Wt H w := hk (.inl ()) w hu
      refine fin w (hw.mono subset_union_left) fun p => ?_
      rw [N_hang, hu, ker_mul_diag]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      have : bf (Kr fun t => k (.inr t)) (κ a) (κ a) = 1 := by
        have h0 : (fun t => k (.inr t)) = fun _ => none := not_Ne h1
        rw [h0]; exact bf_none hκ a a
      rw [this, mul_one]

/-! ### Two pieces with the same root -/

/-- independent given the root -/
def prodK (κ₁ : L → (J → L) → ℝ) (κ₂ : L → (T → L) → ℝ) (a : L) (z : J ⊕ T → L) : ℝ :=
  κ₁ a (fun j => z (.inl j)) * κ₂ a fun t => z (.inr t)

lemma IsKer.prod {κ₁ : L → (J → L) → ℝ} {κ₂ : L → (T → L) → ℝ} (h₁ : IsKer κ₁) (h₂ : IsKer κ₂) :
    IsKer (prodK κ₁ κ₂) := by
  refine ⟨fun a z => mul_nonneg (h₁.nn _ _) (h₂.nn _ _), fun a => ?_⟩
  rw [sum_words_sum]
  simp only [prodK, Sum.elim_inl, Sum.elim_inr]
  rw [← sum_mul_sum, h₁.one, h₂.one, one_mul]

lemma N_prod (κ₁ : L → (J → L) → ℝ) (κ₂ : L → (T → L) → ℝ) {k : J ⊕ T → Option (L → ℝ)}
    (hk : ∀ j w, k j = some w → ∀ a, 0 ≤ w a) (p : L → ℝ) :
    N (prodK κ₁ κ₂) k p = qf (fun u u' : (J → L) × L => Kr (fun j => k (.inl j)) u.1 u'.1
      * bf (Kr fun t => k (.inr t)) (κ₂ u.2) (κ₂ u'.2)) (fun u => p u.2 * κ₁ u.2 u.1) := by
  unfold N
  rw [qf_sum, ← qf_tensor_push (cp_Kr fun j w e => hk (.inl j) w e)
    (cp_Kr fun j w e => hk (.inr j) w e)]
  congr 1
  funext u
  simp only [push, prodK, Sum.elim_inl, Sum.elim_inr]
  exact sum_congr rfl fun a _ => by ring

theorem Rtd.glue {κ₁ : L → (J → L) → ℝ} {κ₂ : L → (T → L) → ℝ} {h₁ : J → Finset L}
    {h₂ : T → Finset L} {D₁ D₂ : Finset L} (hκ₁ : IsKer κ₁) (hκ₂ : IsKer κ₂) (H₁ : Rtd κ₁ h₁ D₁)
    (H₂ : Rtd κ₂ h₂ D₂) (hd : Disjoint D₁ D₂) :
    Rtd (prodK κ₁ κ₂) (Sum.elim h₁ h₂) (D₁ ∪ D₂) := by
  intro k hk ne
  have nn : ∀ p : L → ℝ, (∀ a, 0 ≤ p a) → 0 ≤ N (prodK κ₁ κ₂) k p := fun p hp =>
    N_nn (hκ₁.prod hκ₂).nn hk.nn hp
  set k₁ : J → Option (L → ℝ) := fun j => k (.inl j) with hk₁
  set k₂ : T → Option (L → ℝ) := fun t => k (.inr t) with hk₂
  have ha₁ : Adm h₁ k₁ := fun t w e => hk (.inl t) w e
  have ha₂ : Adm h₂ k₂ := fun t w e => hk (.inr t) w e
  have e0 : ∀ p, N (prodK κ₁ κ₂) k p
      = qf (fun a b => bf (Kr k₂) (κ₂ a) (κ₂ b) * bf (Kr k₁) (κ₁ a) (κ₁ b)) p := fun p => by
    rw [N_prod κ₁ κ₂ hk.nn, qf_root κ₁ _ (fun a b => bf (Kr k₂) (κ₂ a) (κ₂ b))]
  by_cases n1 : Ne k₁
  · by_cases n2 : Ne k₂
    · obtain ⟨⟨a1, t₁, V₁, _, _, hV₁, _⟩, g1⟩ := H₁ k₁ ha₁ n1
      have G1 := H₁ k₁ ha₁ n1
      obtain ⟨⟨a2, t, V, t0, t1, hV, hle⟩, g2⟩ := H₂ k₂ ha₂ n2
      have d1 := bf_u1 κ₁ k₁
      have d2 := bf_u1 κ₂ k₂
      set U : L → ℝ := fun a => V a * N κ₁ k₁ (u1 a) with hU
      have hUw : Wt (D₁ ∪ D₂) U := by rw [union_comm]; exact hV.mul a1 hd.symm
      have le : ∀ p : L → ℝ, (∀ a, 0 ≤ p a) → N (prodK κ₁ κ₂) k p
          ≤ t * (2 * ∑ a, U a * p a ^ 2) + (1 - t) * N κ₁ k₁ p := by
        intro p hp
        rw [N_prod κ₁ κ₂ hk.nn]
        have hq : ∀ q : L → ℝ, (∀ a, 0 ≤ q a) → qf (fun a b => bf (Kr k₂) (κ₂ a) (κ₂ b)) q
            ≤ t * qf (ker (some V)) q + (1 - t) * qf (ker none) q := fun q hq => by
          rw [← qf_push (cp_Kr ha₂.nn) κ₂ q]; exact hle q hq
        have hF : ∀ u : (J → L) × L, 0 ≤ p u.2 * κ₁ u.2 u.1 := fun u =>
          mul_nonneg (hp _) (hκ₁.nn _ _)
        refine (qf_tensor_le (cp_Kr ha₁.nn) hq hF).trans (le_of_eq ?_)
        · rw [qf_root, qf_root, ker_mul_diag]
          simp only [ker, one_mul, d1]
          rw [show N κ₁ k₁ p = _ from qf_push (cp_Kr ha₁.nn) κ₁ p]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · refine (a1.mul a2 hd).anti (fun a => nn _ (u1_nn a)) fun a => le_of_eq ?_
        rw [e0, ← d1, ← d2]
        simp [qf, bf, u1, mul_comm]
      · refine R3.mix (F₁ := fun p => 2 * ∑ a, U a * p a ^ 2)
          ⟨1, U, zero_le_one, le_rfl, hUw, fun p _ => by rw [qf_some]; linarith⟩
          (G1.1.2.mono subset_union_left) t0 t1 le
      · refine (le _ one4_nn).trans ?_
        simp only [one4, one_pow, mul_one]
        have := mul_le_mul_of_nonneg_left hUw.sum_le t0
        have := mul_le_mul_of_nonneg_left g1 (sub_nonneg.2 t1)
        change t * (2 * ∑ a, U a) + (1 - t) * N κ₁ k₁ one4 ≤ 8
        linarith
    · have e : N (prodK κ₁ κ₂) k = N κ₁ k₁ := by
        funext p
        rw [e0, not_Ne n2]
        simp only [bf_none hκ₂, one_mul]
        exact (qf_push (cp_Kr ha₁.nn) κ₁ p).symm
      rw [e]
      exact ⟨(H₁ k₁ ha₁ n1).1.mono subset_union_left, (H₁ k₁ ha₁ n1).2⟩
  · have n2 : Ne k₂ := by
      obtain ⟨j | t, hj⟩ := ne
      · exact absurd ⟨j, hj⟩ n1
      · exact ⟨t, hj⟩
    have e : N (prodK κ₁ κ₂) k = N κ₂ k₂ := by
      funext p
      rw [e0, not_Ne n1]
      simp only [bf_none hκ₁, mul_one]
      exact (qf_push (cp_Kr ha₂.nn) κ₂ p).symm
    rw [e]
    exact ⟨(H₂ k₂ ha₂ n2).1.mono subset_union_right, (H₂ k₂ ha₂ n2).2⟩

end
end Cactus

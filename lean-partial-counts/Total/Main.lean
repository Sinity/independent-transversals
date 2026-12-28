import Total.Choices
import Activity.RingCompare

/-!
# Equality in the published comparison of total weights

`row_bound` removes the hypothesis `RowBound` of `Ring.total_eq_iff`, by the published theorem
`Neutral.ringOcc_le` (`row_ring` in `CheckActivity.lean`). `total_ring_eq_iff` is the case of equality
of `total_ring`, in the published definitions.
-/

open Finset
open scoped Classical

namespace Total

open ExactRows ExactRows.System

/-- The scalar condition of the published theorems. It holds exactly up to `τ = 3.07087…`. -/
abbrev Below (t : ℝ) : Prop := t / √(1 + 4 * t) ≤ Real.log ((1 + √(1 + 4 * t)) / 2)

section
variable {V : Type} [Fintype V] {n : ℕ} (S : System V n)

/-- `if_congr` for any two decision procedures. -/
lemma ite_iff {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) (a : ℝ) :
    (if p then a else 0) = if q then a else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right fun hq ↦ hp (h.mpr hq)]

/-- The conflict graph on the labels sorted by rows. -/
def graph : SimpleGraph (Σ i : Fin n, {x // S.row x = i}) where
  Adj u v := S.edge u.2.1 v.2.1
  symm := ⟨fun _ _ h ↦ S.sym h⟩
  loopless := ⟨fun _ h ↦ S.cross h rfl⟩

lemma same_graph : Same (graph S) (fun v ↦ S.w v.2.1) S (Equiv.refl _)
    (Equiv.sigmaFiberEquiv S.row) where
  row v := v.2.2
  w _ := rfl
  edge u v := by
    refine ⟨fun h ↦ ⟨fun e ↦ S.cross h ?_, h⟩, fun h ↦ h.2⟩
    exact u.2.2.trans (e.trans v.2.2.symm)

lemma isSystem_graph (hd : ∀ x, S.load x ≤ 1) : IsSystem (graph S) fun v ↦ S.w v.2.1 where
  nonneg v := S.pos _
  rows i := by
    rw [← S.mass i, ← sum_filter]
    exact (sum_subtype (univ.filter fun x ↦ S.row x = i) (fun x ↦ by simp) S.w).symm
  conflicts v := by
    refine le_trans (le_of_eq ?_) (hd v.2.1)
    rw [System.load, ← Equiv.sum_comp (Equiv.sigmaFiberEquiv S.row), sum_filter]
    refine sum_congr rfl fun u _ ↦ ite_iff ⟨fun h ↦ h.2, fun h ↦ ⟨fun e ↦ S.cross h ?_, h⟩⟩ _
    exact v.2.2.trans (e.symm.trans u.2.2.symm)

end

/-- The bound for single rows, from the published theorem. -/
theorem row_bound {t : ℝ} (ht : 0 < t) (hB : Below t) : Ring.RowBound t := by
  intro V _ n S hd i
  have h := Neutral.ringOcc_le (isSystem_graph S hd) ht hB i
  have hQ := Ring.Q_pos S ht.le
  have e1 := used_eq (same_graph S) t i
  have e2 := total_eq (same_graph S) t
  have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [Neutral.occupancy, Neutral.Z, count, e1, e2, hc, Neutral.ringOcc, Neutral.ringZ, Neutral.root,
    sub_div (Ring.Q S t), div_self hQ.ne', Equiv.refl_apply] at h
  have h1 := sub_le_sub_iff_left (1 : ℝ) |>.mp h
  refine h1.trans (le_of_eq ?_)
  rw [Ring.ringQ, show (1 + √(1 + 4 * t)) / 2 - 1 = (√(1 + 4 * t) - 1) / 2 by ring,
    div_mul_div_comm, one_mul]

section
variable {V : Type} [Fintype V] {n : ℕ} {S : System V n}

/-- **Equality for the total weight**, for `ExactRows.System`, without a hypothesis on single rows. -/
theorem total_eq_iff [NeZero n] (hn : 3 ≤ n) (hd : ∀ x, S.load x ≤ 1) {t : ℝ} (ht : 0 < t)
    (hB : Below t) : Ring.Q S t = Ring.ringQ n t ↔ Ring.RingLike S :=
  Ring.total_eq_iff hn hd ht fun s hs hst ↦ row_bound hs (Neutral.Below.mono hs hst hB)

end

section
variable {R : Type} {L : R → Type} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-- A published system as an `ExactRows.System`. -/
noncomputable def sys (hG : IsSystem G m) {n : ℕ} (e : R ≃ Fin n) : System (Σ r, L r) n where
  row v := e v.1
  w := m
  pos := hG.nonneg
  mass i := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single (e.symm i)]
    · simpa using hG.rows (e.symm i)
    · intro r hr
      refine sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ hr ?_
      rw [← h, e.symm_apply_apply]
  edge u v := u.1 ≠ v.1 ∧ G.Adj u v
  sym h := ⟨h.1.symm, h.2.symm⟩
  cross h h' := h.1 (e.injective h')

lemma same_sys (hG : IsSystem G m) {n : ℕ} (e : R ≃ Fin n) :
    Same G m (sys hG e) e (Equiv.refl _) := ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

lemma load_sys (hG : IsSystem G m) {n : ℕ} (e : R ≃ Fin n) (v) : (sys hG e).load v ≤ 1 := by
  refine le_trans (le_of_eq ?_) (hG.conflicts v)
  rw [System.load, sum_filter]
  exact sum_congr rfl fun u _ ↦ if_congr ⟨fun h ↦ ⟨h.1.symm, h.2⟩, fun h ↦ ⟨h.1.symm, h.2⟩⟩ rfl rfl

/-- The two definitions of a ring agree, for one order of the rows. -/
lemma ring_iff_of_order (hG : IsSystem G m) {n : ℕ} [NeZero n] (hn : 1 < n) (e : R ≃ Fin n)
    (e' : Equiv.Perm (Fin n)) (κ : R ≃ ZMod n) (hκ : ∀ r, κ r = ZMod.finEquiv n (e' (e r))) :
    (∃ up, Ring.IsRing (Ring.relabel (sys hG e) e') up) ↔ IsRing G m κ.symm := by
  have hrow (r : R) (k : ZMod n) : e' (e r) = (ZMod.finEquiv n).symm k ↔ r = κ.symm k := by
    rw [Equiv.eq_symm_apply, hκ, RingEquiv.eq_symm_apply]
  have hsucc (r s : R) : e' (e s) = e' (e r) + 1 ↔ κ s = κ r + 1 := by
    rw [hκ, hκ, ← map_one (ZMod.finEquiv n), ← map_add, (ZMod.finEquiv n).injective.eq_iff]
  have hmass (P : (Σ r, L r) → Prop) (k : ZMod n) :
      ∑ x : {x // 0 < (sys hG e).w x}, (if (Ring.relabel (sys hG e) e').row x =
        (ZMod.finEquiv n).symm k ∧ P x.1 then (Ring.relabel (sys hG e) e').w x else 0) =
      ∑ a with P ⟨κ.symm k, a⟩, m ⟨κ.symm k, a⟩ := by
    refine (Ring.pos_sum (sys hG e) fun v ↦
      e' (e v.1) = (ZMod.finEquiv n).symm k ∧ P v).trans ?_
    rw [Fintype.sum_sigma, Fintype.sum_eq_single (κ.symm k), sum_filter]
    · refine sum_congr rfl fun a _ ↦ if_congr ?_ rfl rfl
      exact and_iff_right ((hrow _ _).mpr rfl)
    · intro r hr
      exact sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ hr ((hrow _ _).mp h.1)
  constructor
  · rintro ⟨up, h⟩
    refine ⟨{v | ∃ hv : 0 < m v, up ⟨v, hv⟩ = false}, fun k ↦ ?_, fun k u v hu huv hu0 hv0 ↦ ?_⟩
    · refine (hmass (fun v ↦ ∃ hv : 0 < m v, up ⟨v, hv⟩ = false) k).symm.trans
        (Eq.trans ?_ (h.mass ((ZMod.finEquiv n).symm k) false))
      refine sum_congr rfl fun x _ ↦ ite_iff (and_congr Iff.rfl ?_) _
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.2, h⟩⟩
    · have h1 := h.edge ⟨u, hu0⟩ ⟨v, hv0⟩
      have hf (w) (hw : 0 < m w) : w ∈ {v | ∃ hv : 0 < m v, up ⟨v, hv⟩ = false} ↔
          up ⟨w, hw⟩ = false := ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hw, h⟩⟩
      have hk : κ u.1 = k := by rw [hu, κ.apply_symm_apply]
      rw [hf u hu0, hf v hv0, Equiv.eq_symm_apply, Equiv.eq_symm_apply, ← hk, eq_sub_iff_add_eq,
        ← and_iff_right (a := u.1 ≠ v.1) (b := G.Adj u v) huv.symm, Bool.not_eq_false]
      have a1 : (Ring.relabel (sys hG e) e').row ⟨v, hv0⟩ =
          (Ring.relabel (sys hG e) e').row ⟨u, hu0⟩ + 1 ↔ κ v.1 = κ u.1 + 1 := hsucc u.1 v.1
      have a2 : (Ring.relabel (sys hG e) e').row ⟨u, hu0⟩ =
          (Ring.relabel (sys hG e) e').row ⟨v, hv0⟩ + 1 ↔ κ v.1 + 1 = κ u.1 :=
        (hsucc v.1 u.1).trans eq_comm
      refine h1.trans (or_congr ((and_congr_right fun _ ↦ and_congr_right fun _ ↦ a1).trans ?_)
        ((and_congr_right fun _ ↦ and_congr_right fun _ ↦ a2).trans ?_))
      · tauto
      · rw [Bool.not_eq_false]
        tauto
  · rintro ⟨first, h1, h2⟩
    refine ⟨fun x ↦ decide (x.1 ∉ first), fun i b ↦ ?_, fun x y ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := (ZMod.finEquiv n).symm.surjective i
      refine Eq.trans ?_ ((hmass (fun v ↦ decide (v ∉ first) = b) k).trans ?_)
      · exact sum_congr rfl fun x _ ↦ ite_iff Iff.rfl _
      have h3 := h1 k
      cases b with
      | false => simpa using h3
      | true =>
        have h4 := sum_filter_add_sum_filter_not univ (fun a ↦ (⟨κ.symm k, a⟩ : Σ r, L r) ∈ first)
          fun a ↦ m ⟨κ.symm k, a⟩
        rw [hG.rows, h3] at h4
        simp only [decide_eq_true_eq]
        linarith
    · change (x.1.1 ≠ y.1.1 ∧ G.Adj x.1 y.1) ↔ (_ ∧ _ ∧ e' (e y.1.1) = e' (e x.1.1) + 1) ∨
        (_ ∧ _ ∧ e' (e x.1.1) = e' (e y.1.1) + 1)
      rw [hsucc, hsucc]
      by_cases hxy : x.1.1 = y.1.1
      · have : Fact (1 < n) := ⟨hn⟩
        simp [hxy]
      · have h3 := h2 (κ x.1.1) x.1 y.1 (κ.symm_apply_apply _).symm (Ne.symm hxy) x.2 y.2
        rw [and_iff_right hxy, h3, Equiv.eq_symm_apply, Equiv.eq_symm_apply, eq_sub_iff_add_eq,
          eq_comm (a := κ y.1.1 + 1)]
        simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_not]
        tauto

/-- The two definitions of a ring agree, for at least two rows. -/
theorem ringLike_iff (hG : IsSystem G m) {n : ℕ} [NeZero n] (hn : 1 < n) (e : R ≃ Fin n) :
    Ring.RingLike (sys hG e) ↔ ∃ r : ZMod n → R, Function.Bijective r ∧ IsRing G m r := by
  constructor
  · rintro ⟨e', h⟩
    let κ : R ≃ ZMod n := e.trans (e'.trans (ZMod.finEquiv n).toEquiv)
    exact ⟨κ.symm, κ.symm.bijective, (ring_iff_of_order hG hn e e' κ fun _ ↦ rfl).mp h⟩
  · rintro ⟨r, hr, h⟩
    let κ : R ≃ ZMod n := (Equiv.ofBijective r hr).symm
    refine ⟨e.symm.trans (κ.trans (ZMod.finEquiv n).symm.toEquiv), ?_⟩
    refine (ring_iff_of_order hG hn e _ κ fun s ↦ ?_).mpr h
    simp

/-- **The case of equality in `total_ring`.** For at least three rows and activity up to the threshold,
the total weight equals that of the ring of the same size exactly if the system is one ring of all its
rows, without the labels of mass `0`. -/
theorem total_ring_eq_iff (hG : IsSystem G m) (h3 : 3 ≤ Fintype.card R) {t : ℝ} (ht : 0 < t)
    (hB : t / √(1 + 4 * t) ≤ Real.log ((1 + √(1 + 4 * t)) / 2)) :
    let ρ := (1 + √(1 + 4 * t)) / 2
    ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x =
        ρ ^ (2 * Fintype.card R) + (ρ - 1) ^ (2 * Fintype.card R) ↔
      ∃ r : ZMod (Fintype.card R) → R, Function.Bijective r ∧ IsRing G m r := by
  intro ρ
  have : NeZero (Fintype.card R) := ⟨by omega⟩
  let e := Fintype.equivFin R
  rw [← ringLike_iff hG (by omega) e, ← total_eq_iff h3 (load_sys hG e) ht hB, total_eq (same_sys hG e) t,
    Ring.ringQ, show ρ - 1 = (√(1 + 4 * t) - 1) / 2 by simp only [ρ]; ring]

/-- The range of `t` in `total_ring_eq_iff` contains the interval up to `3`. -/
theorem below_of_le_three {t : ℝ} (ht : 0 < t) (h : t ≤ 3) : Below t :=
  Neutral.Below.mono ht h Neutral.below_three

/-- **Graphs.** `n ≥ 3` rows of `2d` vertices, at most `d` neighbours in the other rows. The partial
independent transversals with weights `(2 / d) ^ size` have total weight `4 ^ n + 1` exactly for the ring. -/
theorem partial_transversals_eq_iff {d : ℕ} (hd : 0 < d) (G : SimpleGraph (Σ r, L r))
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) (h3 : 3 ≤ Fintype.card R) :
    ∑ x with IsChoice G univ x, (2 / d : ℝ) ^ #{r | x r ≠ none} = 4 ^ Fintype.card R + 1 ↔
      ∃ r : ZMod (Fintype.card R) → R, Function.Bijective r ∧ IsRing G (fun _ ↦ 1 / d) r := by
  have hG := CheckFree.isSystem_of_graph hd G rows degree
  have h := total_ring_eq_iff hG h3 two_pos Neutral.below_two
  have hs : √(1 + 4 * 2 : ℝ) = 3 := by
    rw [show (1 + 4 * 2 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : ((1 + 3 : ℝ) / 2) ^ (2 * Fintype.card R) + ((1 + 3) / 2 - 1) ^ (2 * Fintype.card R) =
      4 ^ Fintype.card R + 1 := by
    rw [pow_mul, pow_mul]; norm_num
  simp only [hs, h4] at h
  rw [← h]
  refine Eq.congr_left (sum_congr rfl fun x _ ↦ ?_)
  rw [weight, ← prod_const, prod_filter]
  refine prod_congr rfl fun r _ ↦ ?_
  cases x r with
  | none => simp
  | some a => simp [div_eq_mul_inv]

end

end Total

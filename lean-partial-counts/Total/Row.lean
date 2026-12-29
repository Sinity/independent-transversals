import Total.Main
import Total.Path

/-!
# Equality in the published comparison of one row

`row_ring_eq_iff` is the case of equality of `row_ring`, in the published definitions: for at least three
rows, one single row is used as rarely as in the ring exactly if the system is one ring of all its rows.
-/

open Finset Neutral
open scoped Classical

namespace Total

open ExactRows ExactRows.System

namespace Row

/-- The empty probability in the ring, from the deletion of one row. -/
lemma ring_empty {t : ℝ} (ht : 0 < t) (n : ℕ) {r : ℝ} (hr' : r = par t/(1+par t)) :
    1/t * (1/(1/r - r + 2 * del r n)) =
      1/√(1+4*t) * ((root t ^ (2*(n+1)) - (root t - 1) ^ (2*(n+1))) / ringZ (n+1) t) := by
  obtain ⟨hs, h1, h3, -⟩ := par_spec ht
  rw [← h3]
  set s := par t with hsdef
  have hsn : (1+s) ≠ 0 := by positivity
  have hr : 0 < r := by rw [hr']; positivity
  have hcl := del_closed hr n
  have e1 : 1/r - r = (1+2*s)/(s*(1+s)) := by rw [hr']; field_simp; ring
  have hp : r^(2*(n+1)) = s^(2*(n+1)) / (1+s)^(2*(n+1)) := by rw [hr', div_pow]
  have hZ := ringZ_pos (n := n+1) ht.le
  rw [ringZ, root_eq ht, ← hsdef, add_sub_cancel_left] at *
  set p := s^(2*(n+1)) with hpdef
  set q := (1+s)^(2*(n+1)) with hqdef
  have hq : 0 < q := by positivity
  have hp0 : 0 < p := by positivity
  have hpq : p < q := pow_lt_pow_left₀ (by linarith) hs.le (by omega)
  have hqp : q - p ≠ 0 := by linarith
  have hdel : del r n = (1+2*s)/(s*(1+s)) * (p/(q-p)) := by
    have e2 : 1 - r^2 = r * ((1+2*s)/(s*(1+s))) := by rw [← e1]; field_simp
    rw [hp, e2, show 1 - p/q = (q-p)/q by field_simp] at hcl
    have hcl' : r * (del r n * (q-p)) = r * ((1+2*s)/(s*(1+s)) * p) := by
      have : r * del r n * ((q-p)/q) * q = r * ((1+2*s)/(s*(1+s))) * (p/q) * q := by rw [hcl]
      rw [show r * del r n * ((q-p)/q) * q = r * (del r n * (q-p)) by field_simp,
        show r * ((1+2*s)/(s*(1+s))) * (p/q) * q = r * ((1+2*s)/(s*(1+s)) * p) by
          field_simp] at this
      exact this
    rw [mul_div_assoc', eq_div_iff hqp]
    exact mul_left_cancel₀ hr.ne' hcl'
  have hqp' : q + p ≠ 0 := by positivity
  have e3 : 1/r - r + 2 * del r n = (1+2*s)/(s*(1+s)) * ((q+p)/(q-p)) := by
    rw [e1, hdel]; field_simp; ring
  rw [e3, ← h1]
  field_simp

variable {R : Type} {L : R → Type} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-- Equality for row `i` gives the state of every label of row `i`. -/
theorem states (hG : IsSystem G m) (h2 : 2 ≤ Fintype.card R) {t : ℝ} (ht : 0 < t)
    (hB : Neutral.Below t) (i : R) (h : occupancy G m t i ≤ ringOcc (Fintype.card R) t) :
    ∃ r, Range r ∧ ∀ a, 0 < m ⟨i, a⟩ → St r G m (univ.erase i) (nbr G ⟨i, a⟩) := by
  obtain ⟨hs, h1, -, -⟩ := par_spec ht
  have hL : rate (par t) ≤ Real.log (1+par t) := (below_iff ht).mp hB
  set r := par t/(1+par t) with hr'
  have hr : 0 < r := by positivity
  have hr2 : r < 1 := by rw [hr', div_lt_one (by positivity)]; linarith
  have hrs : r/(1-r) = par t := by
    have : 1 - r = 1/(1+par t) := by rw [hr']; field_simp; ring
    rw [this, hr']; field_simp
  have hR : Range r := ⟨hr, hr2, by rw [hrs]; exact hL⟩
  have hfull (k : R) : mass m k = 2 := hG.rows k
  have hvac : vac (r/(1-r)) m = fun _ ↦ 1/t := by
    funext k
    simp only [hrs, vac, h1, hfull, sub_self, mul_zero, add_zero]
  have hcard : #((univ : Finset R).erase i) = Fintype.card R - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ]
  have hne : ((univ : Finset R).erase i).Nonempty := card_pos.mp (by omega)
  have hP := isSystem_partial hG
  refine ⟨r, hR, ?_⟩
  have hroom := (full_room hG i hne).1
  have key := deletion_eq hR (mem_univ i) hne hP (by rw [hfull]; norm_num)
    (by rw [hfull]; linarith) ?_
  · intro a ha
    obtain ⟨k1, k2⟩ := key.2.2 a ha
    exact ⟨key.2.1, k1, k2⟩
  rw [hvac, hcard, hfull]
  have hC := FreeLabel.count_pos (G := G) hG.nonneg (fun _ : R ↦ one_div_pos.mpr ht) univ
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card R = n+1 := ⟨Fintype.card R - 1, by omega⟩
  rw [occupancy_eq hG.nonneg ht, ringOcc, hn, ← ring_empty ht n hr', sub_le_sub_iff_left,
    mul_div_assoc] at h
  have h4 := le_of_mul_le_mul_left h (by positivity)
  have hBp : 0 < 1/r - r + 2 * del r n := by
    have := del_pos hr n
    have : 1 < 1/r := by rw [lt_div_iff₀ hr]; linarith
    linarith
  rw [div_le_div_iff₀ hBp hC, one_mul] at h4
  rw [hn, Nat.add_sub_cancel]
  linarith

/-- If every label has conflicts of mass one in one row, and all rows are connected, the system is one
ring. -/
theorem ringLike_of_cycle (hG : IsSystem G m) {n : ℕ} [NeZero n] (h3 : 3 ≤ n) (e : R ≃ Fin n) (i : R)
    (hhalf : ∀ v, 0 < m v → ∃ l, mark (nbr G v) m l = 1)
    (hc : ∀ X, Closed G m X → i ∈ X → ∀ j, j ∈ X) : Ring.RingLike (sys hG e) := by
  have hP := isSystem_partial hG
  have one {v w : Σ r, L r} {l : R} (hl : mark (nbr G v) m l = 1) (hw : 0 < m w)
      (hvw : w ∈ nbr G v) : w.1 = l := by
    by_contra hne
    obtain ⟨j, c⟩ := w
    have h1 := load_part_le hP {j, l} v
    rw [sum_pair hne, hl] at h1
    have h2 : 0 < mark (nbr G v) m j := by
      refine sum_pos' (fun a _ ↦ ?_) ⟨c, mem_univ c, by rwa [ite_eq_left hvw]⟩
      split_ifs
      exacts [hG.nonneg _, le_rfl]
    linarith
  have hT : Ring.Tight (sys hG e) := by
    refine ⟨fun v hv ↦ le_antisymm (load_sys hG e v) ?_, fun x y z hx hy hz hxy hxz ↦ ?_⟩
    · obtain ⟨l, hl⟩ := hhalf v hv
      rw [← hl]
      calc mark (nbr G v) m l ≤ ∑ j, mark (nbr G v) m j :=
            single_le_sum (fun j _ ↦ mark_nonneg hG.nonneg _ j) (mem_univ l)
        _ = _ := by
          rw [System.load]
          refine Eq.trans ?_ (Fintype.sum_sigma _).symm
          refine sum_congr rfl fun j _ ↦ sum_congr rfl fun c _ ↦ ite_iff ?_ _
          exact ⟨fun h ↦ ⟨h.1.symm, h.2⟩, fun h ↦ ⟨h.1.symm, h.2⟩⟩
    · obtain ⟨l, hl⟩ := hhalf x hx
      have a1 := one hl hy ⟨hxy.1.symm, hxy.2⟩
      have a2 := one hl hz ⟨hxz.1.symm, hxz.2⟩
      exact congrArg e (a1.trans a2.symm)
  refine Ring.ringLike_of_connected hT h3 fun A hA hcl ↦ ?_
  -- the closed set `A` or its complement contains `i`
  have cl : Closed G m {j | e j ∈ A} := fun u v hu hu0 hv0 huv ↦
    hcl (e u.1) hu (e v.1) ⟨u, v, hu0, hv0, rfl, rfl, huv.1.symm, huv.2⟩
  have cl' : Closed G m {j | e j ∉ A} := fun u v hu hu0 hv0 huv hvA ↦
    hu (hcl (e v.1) hvA (e u.1) ⟨v, u, hv0, hu0, rfl, rfl, huv.1, huv.2.symm⟩)
  by_cases hi : e i ∈ A
  · rw [eq_univ_iff_forall]
    intro k
    simpa using hc _ cl hi (e.symm k)
  · obtain ⟨k, hk⟩ := hA
    have := hc _ cl' hi (e.symm k)
    simp only [Set.mem_ofPred_eq, e.apply_symm_apply] at this
    exact absurd hk this

/-- In a ring every row is used with the probability `ringOcc`. -/
theorem occupancy_of_ringLike (hG : IsSystem G m) {n : ℕ} [NeZero n] (e : R ≃ Fin n)
    (h : Ring.RingLike (sys hG e)) {t : ℝ} (ht : 0 < t) (hB : Neutral.Below t) (i : R) :
    occupancy G m t i = ringOcc (Fintype.card R) t := by
  have hn : Fintype.card R = n := by rw [Fintype.card_congr e, Fintype.card_fin]
  have hZ (s : ℝ) (hs : 0 ≤ s) : Z G m s = ringZ n s := by
    rw [Z, count, total_eq (same_sys hG e) s, h.Q_eq hs, Ring.ringQ, ringZ, root]
    congr 2
    ring
  obtain ⟨k, hk⟩ : ∃ k, n = k+1 := ⟨n-1, by have := NeZero.pos n; omega⟩
  have d1 := (hasDerivAt_Z (G := G) hG.nonneg ht).log (Z_pos hG.nonneg ht.le).ne'
  have d2 := ring_log_deriv (n := k) ht
  rw [← hk] at d2
  have d3 := d1.congr_of_eventuallyEq (f₁ := fun t ↦ Real.log (ringZ n t)) (by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [hZ s hs.le])
  have h1 := d3.unique d2
  have hZ0 := (Z_pos (G := G) hG.nonneg ht.le).ne'
  have h2 : ∑ j, occupancy G m t j = n * ringOcc n t := by
    field_simp at h1
    exact h1
  have h3 := (sum_eq_sum_iff_of_le (s := univ) (f := fun _ : R ↦ ringOcc (Fintype.card R) t)
    (g := occupancy G m t) fun j _ ↦ ringOcc_le hG ht hB j).mp (by
      rw [h2, sum_const, card_univ, nsmul_eq_mul, hn])
  exact (h3 i (mem_univ i)).symm

/-- **The case of equality in `row_ring`.** For at least three rows and activity up to the threshold, one
row is used as rarely as in the ring of the same size exactly if the system is one ring of all its rows,
without the labels of mass `0`. -/
theorem row_ring_eq_iff (hG : IsSystem G m) (h3 : 3 ≤ Fintype.card R) {t : ℝ} (ht : 0 < t)
    (hB : t / √(1 + 4 * t) ≤ Real.log ((1 + √(1 + 4 * t)) / 2)) (i : R) :
    let ρ := (1 + √(1 + 4 * t)) / 2
    let n := Fintype.card R
    1 - 1 / √(1 + 4 * t) *
        ((ρ ^ (2 * n) - (ρ - 1) ^ (2 * n)) / (ρ ^ (2 * n) + (ρ - 1) ^ (2 * n))) =
      (∑ x with IsChoice G univ x ∧ x i ≠ none, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x) /
        ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x ↔
      ∃ r : ZMod (Fintype.card R) → R, Function.Bijective r ∧ IsRing G m r := by
  have : NeZero (Fintype.card R) := ⟨by omega⟩
  let e := Fintype.equivFin R
  change ringOcc (Fintype.card R) t = occupancy G m t i ↔ _
  rw [← ringLike_iff hG (by omega) e]
  refine ⟨fun h ↦ ?_, fun h ↦ (occupancy_of_ringLike hG e h ht hB i).symm⟩
  obtain ⟨r, hR, hst⟩ := states hG (by omega) ht hB i h.ge
  obtain ⟨c1, c2⟩ := cycle hR (isSystem_partial hG) (fun j ↦ hG.rows j) h3 i hst
  exact ringLike_of_cycle hG h3 e i c1 c2

/-- **Strictness for one row.** If the system is not one ring of all its rows, every row is used more
often than in the ring. -/
theorem row_ring_lt (hG : IsSystem G m) (h3 : 3 ≤ Fintype.card R) {t : ℝ} (ht : 0 < t)
    (hB : t / √(1 + 4 * t) ≤ Real.log ((1 + √(1 + 4 * t)) / 2))
    (hr : ¬ ∃ r : ZMod (Fintype.card R) → R, Function.Bijective r ∧ IsRing G m r) (i : R) :
    let ρ := (1 + √(1 + 4 * t)) / 2
    let n := Fintype.card R
    1 - 1 / √(1 + 4 * t) *
        ((ρ ^ (2 * n) - (ρ - 1) ^ (2 * n)) / (ρ ^ (2 * n) + (ρ - 1) ^ (2 * n))) <
      (∑ x with IsChoice G univ x ∧ x i ≠ none, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x) /
        ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x :=
  lt_of_le_of_ne (ringOcc_le hG ht hB i) fun h ↦ hr ((row_ring_eq_iff hG h3 ht hB i).mp h)

/-- **Graphs.** `n ≥ 3` rows of `2d` vertices, at most `d` neighbours in the other rows, partial independent
transversals with weights `(2 / d) ^ size`. One given row is used with the probability of the ring,
`1 - (4 ^ n - 1) / (3 (4 ^ n + 1))`, exactly if the graph is one ring. -/
theorem partial_transversals_row_eq_iff {d : ℕ} (hd : 0 < d) (G : SimpleGraph (Σ r, L r))
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) (h3 : 3 ≤ Fintype.card R) (i : R) :
    (∑ x with IsChoice G univ x ∧ x i ≠ none, (2 / d : ℝ) ^ #{r | x r ≠ none}) /
        ∑ x with IsChoice G univ x, (2 / d : ℝ) ^ #{r | x r ≠ none} =
      1 - 1 / 3 * ((4 ^ Fintype.card R - 1) / (4 ^ Fintype.card R + 1)) ↔
      ∃ r : ZMod (Fintype.card R) → R, Function.Bijective r ∧ IsRing G (fun _ ↦ 1 / d) r := by
  have hG := CheckFree.isSystem_of_graph hd G rows degree
  have h := row_ring_eq_iff hG h3 two_pos below_two i
  have hs : √(1 + 4 * 2 : ℝ) = 3 := by
    rw [show (1 + 4 * 2 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : ((1 + 3 : ℝ) / 2) ^ (2 * Fintype.card R) = 4 ^ Fintype.card R := by
    rw [pow_mul]; norm_num
  have h5 : ((1 + 3 : ℝ) / 2 - 1) ^ (2 * Fintype.card R) = 1 := by norm_num
  simp only [hs, h4, h5] at h
  have hw (x : ∀ r, Option (L r)) : weight (fun _ : Σ r, L r ↦ 2 * (1 / d : ℝ)) (fun _ ↦ 1) univ x =
      (2 / d : ℝ) ^ #{r | x r ≠ none} := by
    rw [weight, ← prod_const, prod_filter]
    refine prod_congr rfl fun r _ ↦ ?_
    cases x r with
    | none => simp
    | some a => simp [div_eq_mul_inv]
  simp only [hw] at h
  rw [← h, eq_comm]

end Row

end Total

import FourRows.Scan

/-! Rows of two: the sharp lower bound for `m + 2 k - 4 t - h`, used beside three four-cliques. -/

namespace FourRows

open Finset

/-! ### Soundness of the scan -/

def pack (Q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | u + 1 => pack Q u + Q u * 2 ^ (8 * u)

theorem pack_lt {Q : ℕ → ℕ} (h : ∀ u, Q u < 256) (u : ℕ) : pack Q u < 2 ^ (8 * u) := by
  induction u with
  | zero => simp [pack]
  | succ u ih =>
    have h1 : Q u * 2 ^ (8 * u) ≤ 255 * 2 ^ (8 * u) := Nat.mul_le_mul_right _ (by have := h u; omega)
    have h2 : 2 ^ (8 * (u + 1)) = 256 * 2 ^ (8 * u) := by rw [Nat.mul_succ, pow_add]; ring
    rw [pack, h2]; omega

theorem pack_bit {Q : ℕ → ℕ} (h : ∀ u, Q u < 256) {u v n : ℕ} (hv : v < u) (hn : n < 8) :
    (pack Q u).testBit (8 * v + n) = (Q v).testBit n := by
  induction u with
  | zero => omega
  | succ u ih =>
    rw [pack, add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ (pack_lt h u)]
    split_ifs with hc
    · exact ih (by omega)
    · obtain rfl : v = u := by omega
      congr 1; omega

theorem bit_eq (N k : ℕ) : (N >>> k) % 2 = (N.testBit k).toNat := by
  rw [Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]

theorem low_eq {Q : ℕ → ℕ} (h : ∀ u, Q u < 256)
    (hs : ∀ u < 8, ∀ v < 8, (Q u).testBit v = (Q v).testBit u) {u : ℕ} (hu : u < 8) :
    ∀ k ≤ u, low (pack Q u) u k = Q u % 2 ^ k := by
  intro k
  induction k with
  | zero => intro _; simp [low, Nat.mod_one]
  | succ k ih =>
    intro hk
    rw [low, ih (by omega), bit_eq, pack_bit h (by omega) hu, hs k (by omega) u hu,
      Nat.mod_pow_succ, Nat.toNat_testBit, mul_comm]

theorem scan_sound {t : ℕ} {Q : ℕ → ℕ} (h : ∀ u, Q u < 256)
    (hs : ∀ u < 8, ∀ v < 8, (Q u).testBit v = (Q v).testBit u)
    (hm : ∀ u < 8, Q u ∈ masks (u / 2)) (ha : ∀ u < 8, allowed t u (Q u) = true) :
    ∀ r u, u + r = 8 → scan t r u (pack Q u) = true → good (pack Q 8) = true := by
  intro r
  induction r with
  | zero => intro u hu hg; obtain rfl : u = 8 := by omega
            exact hg
  | succ r ih =>
    intro u hu hg
    rw [scan, force_eq, List.all_eq_true] at hg
    have h1 := hg (Q u) (hm u (by omega))
    rw [ha u (by omega), low_eq h hs (by omega) u le_rfl] at h1
    simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, force_eq] at h1
    exact ih (u + 1) (by omega) h1

/-! ### Neighbour sets of a graph -/

theorem ofBits_mem : ∀ (r : Fin 4) (g : Fin 8 → Bool), (∑ i, (g i).toNat) = 2 →
    (∀ i : Fin 8, i.val / 2 = r.val → g i = false) → Nat.ofBits g ∈ masks r.val := by
  decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
theorem allowed_of : ∀ t ∈ corners, ∀ u : Fin 8, ∀ m ∈ masks (u.val / 2),
    (∀ v : Fin 8, v ≠ u → t.testBit v.val = true → m.testBit v.val = t.testBit u.val) →
    allowed t u.val m = true := by
  decide +kernel

/-- Vertex number `2 i + a` is `(i, a)`. -/
def vtx (u : Fin 8) : Fin 4 × Fin 2 := (⟨u.val / 2, by omega⟩, ⟨u.val % 2, by omega⟩)

def num (x : Fin 4 × Fin 2) : Fin 8 := ⟨2 * x.1.val + x.2.val, by omega⟩

theorem vtx_num (x : Fin 4 × Fin 2) : vtx (num x) = x := by revert x; decide

theorem num_vtx (u : Fin 8) : num (vtx u) = u := by revert u; decide

def corner (x y z : Fin 4 × Fin 2) : ℕ :=
  2 ^ (num x).val + 2 ^ (num y).val + 2 ^ (num z).val

theorem corner_mem : ∀ x y z : Fin 4 × Fin 2, x.1 < y.1 → y.1 < z.1 → corner x y z ∈ corners := by
  decide +kernel

theorem corner_bit : ∀ x y z : Fin 4 × Fin 2, x.1 < y.1 → y.1 < z.1 → ∀ u : Fin 8,
    (corner x y z).testBit u.val = decide (vtx u ∈ ({x, y, z} : Finset (Fin 4 × Fin 2))) := by
  decide +kernel

variable (G : SimpleGraph (Fin 4 × Fin 2)) [DecidableRel G.Adj]

/-- Neighbours of vertex number `u`, as bits. -/
def nbr (u : ℕ) : ℕ :=
  if h : u < 8 then Nat.ofBits fun v : Fin 8 => decide (G.Adj (vtx ⟨u, h⟩) (vtx v)) else 0

theorem nbr_lt (u : ℕ) : nbr G u < 256 := by
  unfold nbr
  split_ifs
  · exact Nat.ofBits_lt_two_pow (n := 8) _
  · norm_num

theorem nbr_bit (u v : Fin 8) :
    (nbr G u.val).testBit v.val = decide (G.Adj (vtx u) (vtx v)) := by
  rw [nbr, dite_eq_left u.isLt, Nat.testBit_ofBits_lt _ _ v.isLt]

theorem bt_eq (i j : Fin 4) (a b : Fin 2) :
    (bt (pack (nbr G) 8) i.val j.val a.val b.val : ℤ) = e G i j a b := by
  have h := pack_bit (nbr_lt G) (u := 8) (v := (num (i, a)).val) (n := (num (j, b)).val)
    (by omega) (by omega)
  rw [nbr_bit, vtx_num, vtx_num] at h
  rw [bt, bit_eq, show 16 * i.val + 8 * a.val + 2 * j.val + b.val
    = 8 * (num (i, a)).val + (num (j, b)).val by simp only [num]; omega, h, e]
  by_cases hh : G.Adj (i, a) (j, b) <;> simp [hh]

theorem dg_eq (i j : Fin 4) (a : Fin 2) :
    (dg (pack (nbr G) 8) i.val j.val a.val : ℤ) = d G i j a := by
  rw [d, Fin.sum_univ_two, ← bt_eq, ← bt_eq, dg]; push_cast; rfl

theorem nn_eq (i j : Fin 4) : (nn (pack (nbr G) 8) i.val j.val : ℤ) = n G i j := by
  rw [n, Fin.sum_univ_two, ← dg_eq, ← dg_eq, nn]; push_cast; rfl

theorem ww_eq (i j k : Fin 4) : (ww (pack (nbr G) 8) i.val j.val k.val : ℤ) = w G i j k := by
  rw [w, Fin.sum_univ_two, ← dg_eq, ← dg_eq, ← dg_eq, ← dg_eq, ww]; push_cast; rfl

theorem tr_eq (i j k : Fin 4) : (tr (pack (nbr G) 8) i.val j.val k.val : ℤ) = T G i j k := by
  simp only [T, Fin.sum_univ_two, ← bt_eq, tr, tt]
  push_cast
  simp only [Fin.val_zero, Fin.val_one]
  ring

theorem pp_eq (o u v y : Fin 4) :
    (pp (pack (nbr G) 8) o.val u.val v.val y.val : ℤ) = p G o u v y := by
  simp only [p, Fin.sum_univ_two, ← bt_eq, ← dg_eq, pp]
  push_cast
  simp only [Fin.val_zero, Fin.val_one]
  ring

variable {G}

theorem good_eq (hr : Rows G) (hd : ∀ v, G.degree v ≤ 2) (h : good (pack (nbr G) 8) = true) :
    14 + 4 * triangles G + paths G ≤ opposites G + 2 * mixed G := by
  have h1 := Nat.le_of_ble_eq_true h
  zify
  rw [triangles_eq G hr, mixed_eq hr hd, paths_eq, opposites]
  push_cast
  simp only [links_eq, ← nn_eq, ← ww_eq, ← tr_eq, ← pp_eq]
  zify at h1
  simp only [trs, wws, pps, mm] at h1
  push_cast at h1
  exact h1

/-- A saturated graph with a triangle. -/
theorem saturated_triangle (hr : Rows G) (hd : ∀ v, G.degree v = 2) (ht : 0 < triangles G) :
    14 + 4 * triangles G + paths G ≤ opposites G + 2 * mixed G := by
  refine good_eq hr (fun v => (hd v).le) ?_
  rw [triangles_sorted G hr] at ht
  obtain ⟨⟨x, y, z⟩, hx⟩ := card_pos.mp ht
  simp only [mem_filter, mem_univ, true_and] at hx
  obtain ⟨⟨o1, o2⟩, a1, a2, a3⟩ := hx
  set S : Finset (Fin 4 × Fin 2) := {x, y, z} with hS
  have hcl : ∀ v ∈ S, ∀ u ∈ S, u ≠ v → G.Adj v u := by
    intro v hv u hu hne
    simp only [hS, mem_insert, mem_singleton] at hv hu
    rcases hv with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | assumption | exact a1.symm | exact a2.symm | exact a3.symm
  have hc : #S = 3 := by
    rw [hS, card_eq_three]; exact ⟨x, y, z, a1.ne, a2.ne, a3.ne, rfl⟩
  have key : ∀ v ∈ S, ∀ u, u ≠ v → (G.Adj v u ↔ u ∈ S) := by
    intro v hv u hne
    have h1 : S.erase v ⊆ G.neighborFinset v := fun u hu => by
      rw [G.mem_neighborFinset]
      exact hcl v hv u (mem_of_mem_erase hu) (ne_of_mem_erase hu)
    have h2 : S.erase v = G.neighborFinset v := eq_of_subset_of_card_le h1 (by
      rw [G.card_neighborFinset_eq_degree, hd, card_erase_of_mem hv, hc])
    rw [← G.mem_neighborFinset, ← h2, mem_erase]
    exact ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩
  have hmem : ∀ u : Fin 8, nbr G u.val ∈ masks (u.val / 2) := by
    intro u
    have := ofBits_mem ⟨u.val / 2, by omega⟩ (fun v => decide (G.Adj (vtx u) (vtx v))) ?_ ?_
    · rw [nbr, dite_eq_left u.isLt]; exact this
    · have h1 := hd (vtx u)
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter] at h1
      refine Eq.trans ?_ h1
      let φ : Fin 8 ≃ Fin 4 × Fin 2 := ⟨vtx, num, num_vtx, vtx_num⟩
      refine Fintype.sum_equiv φ _ _ fun v => ?_
      change _ = if G.Adj (vtx u) (vtx v) then 1 else 0
      by_cases hh : G.Adj (vtx u) (vtx v) <;> simp [hh]
    · intro v hv
      rw [decide_eq_false_iff_not]
      intro hh
      exact hr _ _ hh (Fin.ext hv.symm)
  have hcor := corner_mem x y z o1 o2
  refine scan_sound (t := corner x y z) (nbr_lt G) ?_ ?_ ?_ 8 0 rfl (scan_all _ hcor)
  · intro u hu v hv
    have h1 := nbr_bit G ⟨u, hu⟩ ⟨v, hv⟩
    have h2 := nbr_bit G ⟨v, hv⟩ ⟨u, hu⟩
    simp only at h1 h2
    rw [h1, h2]
    simp only [G.adj_comm]
  · exact fun u hu => hmem ⟨u, hu⟩
  · intro u hu
    refine allowed_of _ hcor ⟨u, hu⟩ _ (hmem ⟨u, hu⟩) fun v hne hv => ?_
    rw [corner_bit x y z o1 o2, decide_eq_true_eq] at hv
    refine (nbr_bit G ⟨u, hu⟩ v).trans ?_
    rw [corner_bit x y z o1 o2]
    have hne' : vtx ⟨u, hu⟩ ≠ vtx v := fun h => hne (by rw [← num_vtx v, ← h, num_vtx])
    simp only [G.adj_comm (vtx ⟨u, hu⟩), key _ hv _ hne', hS]

/-- **Remainder bound.** With two vertices per row, `20 s - 118 ≤ 3 (m + 2 k - 4 t - h)`. -/
theorem remainder (hr : Rows G) (hd : ∀ v, G.degree v ≤ 2) :
    20 * edges G + 3 * (4 * triangles G + paths G) ≤ 118 + 3 * (opposites G + 2 * mixed G) := by
  by_cases hs : edges G = 8 ∧ 0 < triangles G
  · have hd' : ∀ v, G.degree v = 2 := by
      have h1 := G.sum_degrees_eq_twice_card_edges
      have h2 : ∑ v, G.degree v = ∑ _v : Fin 4 × Fin 2, 2 := by
        rw [h1]; change 2 * edges G = _; rw [hs.1]; simp
      exact fun v => (sum_eq_sum_iff_of_le fun v _ => hd v).1 h2 v (mem_univ v)
    have := saturated_triangle hr hd' hs.2
    omega
  obtain ⟨a, b, c, g, e0, l1, l6, l2, l5, l3, l4, e1, e2⟩ := core hr hd
  have es := edges_eq hr
  have r0 := row_le hr hd (i := 0) (j := 1) (k := 2) (l := 3) (by decide)
  have r1 := row_le hr hd (i := 1) (j := 0) (k := 3) (l := 2) (by decide)
  have r2 := row_le hr hd (i := 2) (j := 0) (k := 1) (l := 3) (by decide)
  have r3 := row_le hr hd (i := 3) (j := 0) (k := 1) (l := 2) (by decide)
  rw [n_symm G 1 0] at r1
  rw [n_symm G 2 0, n_symm G 2 1] at r2
  rw [n_symm G 3 0, n_symm G 3 1, n_symm G 3 2] at r3
  simp only [← links_eq, Fintype.card_fin] at es r0 r1 r2 r3
  rw [Fintype.card_fin] at e2
  norm_cast at es r0 r1 r2 r3
  rw [opposites]
  rw [e0] at e1 e2
  generalize links G 0 1 = u at *
  generalize links G 0 2 = v at *
  generalize links G 0 3 = w at *
  generalize links G 1 2 = z at *
  generalize links G 1 3 = y at *
  generalize links G 2 3 = x at *
  by_cases h6 : edges G < 6
  · clear * - e1 h6; omega
  have q1 : u < 5 := by clear * - r0; omega
  have q2 : v < 5 := by clear * - r0; omega
  have q3 : w < 5 := by clear * - r0; omega
  have q4 : x < 5 := by clear * - r2; omega
  have q5 : y < 5 := by clear * - r1; omega
  have q6 : z < 5 := by clear * - r1; omega
  have s8 : 2 * edges G ≤ 16 := by clear * - es r0 r1 r2 r3; linarith
  have t3 : 3 * triangles G ≤ edges G := by clear * - es e0 l1 l2 l3 l4 l5 l6; linarith
  have key := small_fin ⟨u, q1⟩ ⟨v, q2⟩ ⟨w, q3⟩ ⟨x, q4⟩ ⟨y, q5⟩ ⟨z, q6⟩
    (by simpa using r0) (by simp only; clear * - r1; omega) (by simp only; clear * - r2; omega)
    (by simp only; clear * - r3; omega) (by simp only; clear * - es h6; omega)
    ⟨a, by clear * - e0 t3 s8; omega⟩ ⟨b, by clear * - e0 t3 s8; omega⟩
    ⟨c, by clear * - e0 t3 s8; omega⟩ ⟨g, by clear * - e0 t3 s8; omega⟩ l1 l6 l2 l5 l3 l4
    (by simp only; clear * - es e0 hs; omega)
  simp only at key
  rw [e0, show u + x + v + y + w + z = edges G by clear * - es; omega] at key
  clear * - key e1 e2 s8
  omega

end FourRows

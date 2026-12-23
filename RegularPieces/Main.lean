module

public import RegularPieces.Count
public import RegularPieces.Flow
public import RegularPieces.Cut

@[expose] public section

/-!
# Pieces of `2 d` labels
-/

noncomputable section
open Classical Finset
namespace RegularPieces

variable {R K : Type} [Fintype R] [Fintype K] {L : R → Type} [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {pc : (Σ r, L r) → K} {d : ℕ}

/-- Conflicts: adjacent labels in different rows. -/
def Con (G : SimpleGraph (Σ r, L r)) (u v : Σ r, L r) : Prop := u.1 ≠ v.1 ∧ G.Adj u v

/-- The labels of a piece. -/
def piece (pc : (Σ r, L r) → K) (j : K) : Finset (Σ r, L r) := univ.filter fun v => pc v = j

omit [Fintype K] in
theorem mem_piece {j : K} {v : Σ r, L r} : v ∈ piece pc j ↔ pc v = j := by simp [piece]

omit [Fintype K] in
theorem units (j : K) (p : (Σ r, L r) → Prop) :
    (univ.filter fun a : {v // pc v = j} × Fin d => p a.1.1).card =
      d * ((piece pc j).filter p).card := by
  have h : (univ.filter fun a : {v // pc v = j} × Fin d => p a.1.1) =
      (univ.filter fun v : {v // pc v = j} => p v.1) ×ˢ univ := by
    ext a; simp
  rw [h, card_product, card_univ, Fintype.card_fin, mul_comm]
  congr 1
  refine card_bij (fun v _ => v.1) (fun v hv => ?_) (fun _ _ _ _ h => Subtype.ext h) fun v hv => ?_
  · exact mem_filter.mpr ⟨mem_piece.mpr v.2, (mem_filter.mp hv).2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp hv
    exact ⟨⟨v, mem_piece.mp h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩, rfl⟩

omit [Fintype K] in
theorem piece_row (j : K) (k : R) : ((piece pc j).filter fun v => v.1 = k).card = part pc k j := by
  symm
  refine card_bij (fun a _ => ⟨k, a⟩) (fun a ha => ?_) (fun a _ b _ h => by simpa using h) ?_
  · exact mem_filter.mpr ⟨mem_piece.mpr (mem_filter.mp ha).2, rfl⟩
  · rintro ⟨r, a⟩ h
    obtain ⟨h1, h2⟩ := mem_filter.mp h
    obtain rfl : r = k := h2
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, mem_piece.mp h1⟩, rfl⟩

omit [Fintype R] [Fintype K] in
theorem free_symm (j : K) (k l : R) : free G pc j k l = free G pc j l k := by
  refine card_bij (fun c _ => (c.2, c.1)) (fun c hc => ?_) (fun c _ c' _ h => ?_) fun c hc => ?_
  · obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_univ _, h2, h1, fun h => h3 h.symm⟩
  · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp hc
    exact ⟨(c.2, c.1), mem_filter.mpr ⟨mem_univ _, h2, h1, fun h => h3 h.symm⟩, rfl⟩

omit [Fintype K] in
/-- **A table from the cut condition.** -/
theorem table {j : K} (hP : (piece pc j).card = 2 * d)
    (cut : ∀ S T : Finset R, d * ((piece pc j).filter fun v => v.1 ∈ S).card +
      d * ((piece pc j).filter fun v => v.1 ∈ T).card ≤ 2 * d * d +
        ((((piece pc j).filter fun v => v.1 ∈ S) ×ˢ ((piece pc j).filter fun v => v.1 ∈ T)).filter
          fun c => ¬Con G c.1 c.2).card) :
    ∃ X : R → R → ℝ, (∀ k l, 0 ≤ X k l) ∧ (∀ k l, X k l = X l k) ∧
      (∀ k, ∑ l, X k l = d * part pc k j) ∧ (∀ k l, X k l ≤ part pc k j * part pc l j) ∧
        ∀ k l, k ≠ l → X k l ≤ free G pc j k l := by
  let B := {v // pc v = j} × Fin d
  let D := {c : (Σ r, L r) × (Σ r, L r) // pc c.1 = j ∧ pc c.2 = j ∧ ¬Con G c.1 c.2}
  have hB : Fintype.card B = 2 * d * d := by
    have := units (d := d) (pc := pc) j (fun _ => True)
    simp only [filter_true, card_univ] at this
    rw [this, hP]
    ring
  obtain ⟨F, hF1, hF2⟩ := transport (A := B) (B := B) (E := D) (fun a => a.1.1.1) (fun a => a.1.1.1)
    (fun e => e.1.1.1) (fun e => e.1.2.1) rfl (fun S T => by
      have e1 : (univ.filter fun a : B => a.1.1.1 ∈ S).card =
          d * ((piece pc j).filter fun v => v.1 ∈ S).card := by
        convert units (d := d) (pc := pc) j (fun v => v.1 ∈ S)
      have e2 : (univ.filter fun a : B => a.1.1.1 ∈ T).card =
          d * ((piece pc j).filter fun v => v.1 ∈ T).card := by
        convert units (d := d) (pc := pc) j (fun v => v.1 ∈ T)
      have h := cut S T
      rw [← e1, ← e2, ← hB] at h
      refine le_trans (by convert h) (Nat.add_le_add_left (le_of_eq ?_) _)
      symm
      refine card_bij (fun e _ => e.1) (fun e he => ?_) (fun _ _ _ _ h => Subtype.ext h) fun c hc =>
        ?_
      · obtain ⟨-, h1, h2⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_piece.mpr e.2.1, h1⟩,
          mem_filter.mpr ⟨mem_piece.mpr e.2.2.1, h2⟩⟩, e.2.2.2⟩
      · obtain ⟨h1, h2⟩ := mem_filter.mp hc
        obtain ⟨h3, h4⟩ := mem_product.mp h1
        obtain ⟨h5, h6⟩ := mem_filter.mp h3
        obtain ⟨h7, h8⟩ := mem_filter.mp h4
        exact ⟨⟨c, mem_piece.mp h5, mem_piece.mp h7, h2⟩, mem_filter.mpr ⟨mem_univ _, h6, h8⟩, rfl⟩)
  have hp : ∀ k, (univ.filter fun a : B => a.1.1.1 = k).card = d * part pc k j := fun k => by
    rw [units j (fun v => v.1 = k), piece_row]
  let Y : R → R → ℕ := fun k l => (F.filter fun e => e.1.1.1 = k ∧ e.1.2.1 = l).card
  have Y1 : ∀ k, ∑ l, Y k l = d * part pc k j := fun k => by
    rw [← hp, ← hF1, card_eq_sum_card_fiberwise (f := fun e : D => e.1.2.1) (t := univ)
      (fun _ _ => mem_univ _)]
    exact sum_congr rfl fun l _ => by rw [filter_filter]
  have Y2 : ∀ l, ∑ k, Y k l = d * part pc l j := fun l => by
    rw [← hp, ← hF2, card_eq_sum_card_fiberwise (f := fun e : D => e.1.1.1) (t := univ)
      (fun _ _ => mem_univ _)]
    exact sum_congr rfl fun k _ => by rw [filter_filter]; simp only [and_comm, Y]
  -- pairs from two given rows
  have Yle : ∀ k l, ∀ Q : Finset (L k × L l), (∀ a b, pc ⟨k, a⟩ = j → pc ⟨l, b⟩ = j →
      ¬Con G ⟨k, a⟩ ⟨l, b⟩ → (a, b) ∈ Q) → Y k l ≤ Q.card := by
    intro k l Q hQ
    have h1 : ((F.filter fun e => e.1.1.1 = k ∧ e.1.2.1 = l).image Subtype.val) ⊆
        Q.image fun c => ((⟨k, c.1⟩, ⟨l, c.2⟩) : (Σ r, L r) × (Σ r, L r)) := by
      intro c hc
      obtain ⟨⟨⟨⟨r, a⟩, ⟨s, b⟩⟩, h2, h3, h4⟩, he, rfl⟩ := mem_image.mp hc
      obtain ⟨-, h5, h6⟩ := mem_filter.mp he
      obtain rfl : r = k := h5
      obtain rfl : s = l := h6
      exact mem_image.mpr ⟨(a, b), hQ a b h2 h3 h4, rfl⟩
    have h2 := (card_le_card h1).trans card_image_le
    rwa [card_image_of_injective _ Subtype.val_injective] at h2
  have Yp : ∀ k l, Y k l ≤ part pc k j * part pc l j := fun k l => by
    rw [part, part, ← card_product]
    exact Yle k l _ fun a b h1 h2 _ => mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
  have Yf : ∀ k l, k ≠ l → Y k l ≤ free G pc j k l := fun k l hkl =>
    Yle k l _ fun a b h1 h2 h3 => mem_filter.mpr ⟨mem_univ _, h1, h2, fun h => h3 ⟨hkl, h⟩⟩
  refine ⟨fun k l => ((Y k l : ℝ) + Y l k) / 2, fun k l => by positivity, fun k l => by ring,
    fun k => ?_, fun k l => ?_, fun k l hkl => ?_⟩
  · have h1 : ∑ l, (Y k l : ℝ) = d * part pc k j := by exact_mod_cast Y1 k
    have h2 : ∑ l, (Y l k : ℝ) = d * part pc k j := by exact_mod_cast Y2 k
    rw [← sum_div, sum_add_distrib, h1, h2]
    ring
  · have h1 : (Y k l : ℝ) ≤ part pc k j * part pc l j := by exact_mod_cast Yp k l
    have h2 : (Y l k : ℝ) ≤ part pc l j * part pc k j := by exact_mod_cast Yp l k
    linarith
  · have h1 : (Y k l : ℝ) ≤ free G pc j k l := by exact_mod_cast Yf k l hkl
    have h2 : (Y l k : ℝ) ≤ free G pc j k l := by
      rw [free_symm]; exact_mod_cast Yf l k hkl.symm
    linarith

/-- The three kinds of pieces. -/
theorem pieces_bound [Nonempty R] (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (size : ∀ j, {v | pc v = j}.ncard = 2 * d)
    (inside : ∀ u v : Σ r, L r, u.1 ≠ v.1 → G.Adj u v → pc u = pc v)
    (kinds : ∀ j,
      (∃ H : SimpleGraph (Σ r, L r),
        (∀ u v, pc u = j → pc v = j → u.1 ≠ v.1 → G.Adj u v → H.Adj u v) ∧
          ∀ u, pc u = j → {v | pc v = j ∧ H.Adj u v}.ncard = d) ∨
      ((∀ u, pc u = j → {v | v.1 ≠ u.1 ∧ G.Adj u v}.ncard ≤ d) ∧
        ((∀ u v w, pc u = j → u.1 ≠ v.1 → v.1 ≠ w.1 → u.1 ≠ w.1 →
          G.Adj u v → G.Adj v w → ¬G.Adj u w) ∨ {r | ∃ a, pc ⟨r, a⟩ = j}.ncard ≤ 3))) :
    2 * d ^ Fintype.card R ≤
      {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [zero_pow Fintype.card_ne_zero]; simp
  have size' : ∀ j, (piece pc j).card = 2 * d := fun j => by
    rw [← size j, Set.ncard_eq_toFinset_card', piece]
    congr 1
    ext v; simp
  rw [Set.ncard_eq_toFinset_card']
  have hset : {x : ∀ r, L r | ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.toFinset =
      univ.filter fun x : ∀ r, L r => ∀ r s, r ≠ s → ¬G.Adj ⟨r, x r⟩ ⟨s, x s⟩ := by ext x; simp
  rw [hset]
  refine count hd rows size' inside fun j => table (size' j) fun S T => ?_
  have hsym : ∀ u v, Con G u v → Con G v u := fun u v h => ⟨h.1.symm, h.2.symm⟩
  rcases kinds j with ⟨H, h1, h2⟩ | ⟨h1, h2⟩
  · refine cut_regular (size' j) (H := H.Adj) (fun _ _ h => h.symm)
      (fun u hu v hv h => h1 u v (mem_piece.mp hu) (mem_piece.mp hv) h.1 h.2) (fun u hu => ?_)
      (filter_subset _ _) (filter_subset _ _)
    rw [← h2 u (mem_piece.mp hu), Set.ncard_eq_toFinset_card', piece, filter_filter]
    congr 1
    ext v; simp
  · refine cut_free (size' j) hsym (fun u h => h.1 rfl) (fun u hu => ?_) (filter_subset _ _)
      (filter_subset _ _) fun ⟨z, hz, hzS, hzT⟩ u v w hu hv hw huv hvw huw => ?_
    · refine le_trans ?_ (h1 u (mem_piece.mp hu))
      rw [Set.ncard_eq_toFinset_card']
      refine card_le_card fun v hv => ?_
      have := (mem_filter.mp hv).2
      simpa using ⟨this.1.symm, this.2⟩
    · have hUP : ∀ y, (y ∈ (piece pc j).filter (fun v => v.1 ∈ S) ∨
          y ∈ (piece pc j).filter fun v => v.1 ∈ T) → pc y = j := fun y hy =>
        mem_piece.mp (hy.elim (fun h => (mem_filter.mp h).1) fun h => (mem_filter.mp h).1)
      rcases h2 with h2 | h2
      · exact h2 u v w (hUP u hu) huv.1 hvw.1 huw.1 huv.2 hvw.2 huw.2
      · -- a fourth row
        have hrow : ∀ y, (y ∈ (piece pc j).filter (fun v => v.1 ∈ S) ∨
            y ∈ (piece pc j).filter fun v => v.1 ∈ T) → y.1 ≠ z.1 := by
          intro y hy e
          rcases hy with h | h
          · exact hzS (mem_filter.mpr ⟨hz, e ▸ (mem_filter.mp h).2⟩)
          · exact hzT (mem_filter.mpr ⟨hz, e ▸ (mem_filter.mp h).2⟩)
        have h4 : ({u.1, v.1, w.1, z.1} : Finset R).card = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simpa using hrow w hw
          · simpa using ⟨hvw.1, hrow v hv⟩
          · simpa using ⟨huv.1, huw.1, hrow u hu⟩
        have h5 : (({u.1, v.1, w.1, z.1} : Finset R) : Set R) ⊆ {r | ∃ a, pc ⟨r, a⟩ = j} := by
          intro r hr
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact ⟨u.2, hUP u hu⟩
          · exact ⟨v.2, hUP v hv⟩
          · exact ⟨w.2, hUP w hw⟩
          · exact ⟨z.2, mem_piece.mp hz⟩
        have h6 := Set.ncard_le_ncard h5 (Set.toFinite _)
        rw [Set.ncard_coe_finset, h4] at h6
        omega

end RegularPieces

module

public import DegreeTwo.Entropy.Statement
public import DegreeTwo.Entropy.FeesData

@[expose] public section

/-!
# Deletion fees: pairing the outside labels of a deleted block

A `Frame` numbers the outside neighbours of the deleted rows `D` by slots. A pairing of the slots
gives a `Move`. The rewired graph excludes every outside choice with a pair of active slots.
`fee_of_frame` turns the finite checks of `FeesData` into the statement that a charge has a
nonnegative total.
-/

noncomputable section
open Classical Finset
namespace DegreeTwo.Entropy
open DegreeTwo.Delete

variable {R : Type} [Fintype R] {G : Graph R}

/-- `sum_charge_nonneg` with weights. -/
theorem sum_charge_nonneg_weighted {ι : Type} [Fintype ι] {D : Finset R} (w : ι → ℕ)
    (M : ι → Move G D)
    (hD0 : D.Nonempty) (hD2 : D.card ≤ 2) (hD : D.card < Fintype.card R) (hst : Stable G)
    (charge : Choice R → ℤ)
    (h : ∀ x : Choice ↥(Dᶜ), OutLegal G D x →
      2 ^ D.card * ((∑ i, if Legal (rewire (M i)) x then w i else 0 : ℕ) : ℤ) -
        ((∑ i, w i : ℕ) : ℤ) * Delete.ext G D x ≤
        ∑ y ∈ univ.filter (fun y : Choice ↥D => Legal G (glue D x y)), charge (glue D x y)) :
    0 ≤ ∑ x ∈ legal G, charge x := by
  refine sum_charge_nonneg (ι := Σ i, Fin (w i)) (fun i => M i.1) hD0 hD2 hD hst charge
    1 fun x hx => ?_
  have e1 : (univ.filter fun i : Σ i, Fin (w i) => Legal (rewire (M i.1)) x).card =
      ∑ i, if Legal (rewire (M i)) x then w i else 0 := by
    rw [card_filter, Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : Legal (rewire (M i)) x <;> simp [hi]
  have e2 : Fintype.card (Σ i, Fin (w i)) = ∑ i, w i := by simp
  rw [e1, e2, Nat.cast_one, one_mul]
  exact h x hx

/-- The slots `s < n` of the deleted rows `D`: `occ s` is the outside label, `L s` are its
neighbours counted at `s`. -/
structure Frame (G : Graph R) (D : Finset R) (n : ℕ) (occ : ℕ → Option (Vertex R))
    (L : ℕ → Finset (Vertex R)) : Prop where
  out : ∀ s v, occ s = some v → v.1 ∉ D
  inc : ∀ s < n, ∀ v y, occ s = some v → y ∈ L s → y.1 ∈ D ∧ G.adj v y
  uniq : ∀ s < n, ∀ t < n, ∀ v y, occ s = some v → occ t = some v → y ∈ L s → y ∈ L t → s = t
  cover : ∀ v y, v.1 ∉ D → y.1 ∈ D → G.adj v y → ∃ s < n, occ s = some v ∧ y ∈ L s

/-- The pairing `π` uses every slot at most as often as it has neighbours. -/
def PairOK (n : ℕ) (L : ℕ → Finset (Vertex R)) (π : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ π, p.1 < n ∧ p.2 < n) ∧ ∀ s < n, cnt π s ≤ (L s).card

/-- The conflicts that the pairing `π` adds. -/
def PAdd (D : Finset R) (occ : ℕ → Option (Vertex R)) (π : List (ℕ × ℕ))
    (x y : Vertex ↥(Dᶜ)) : Prop :=
  x.1 ≠ y.1 ∧ ∃ p ∈ π, (occ p.1 = some (includeV x) ∧ occ p.2 = some (includeV y)) ∨
    (occ p.2 = some (includeV x) ∧ occ p.1 = some (includeV y))

omit [Fintype R] in
theorem includeV_inj' {S : Finset R} {a b : Vertex ↥S} (h : includeV a = includeV b) : a = b := by
  unfold includeV at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (Subtype.ext h1) h2

omit [Fintype R] in
theorem sum_one_occ {S : Finset R} (o : Option (Vertex R)) (c : Prop) [Decidable c]
    [∀ y : Vertex ↥S, Decidable (c ∧ o = some (includeV y))] :
    (∑ y : Vertex ↥S, if c ∧ o = some (includeV y) then 1 else 0) ≤ if c then 1 else 0 := by
  by_cases hc : c
  · simp only [hc, true_and, ite_true]
    rw [← card_filter]
    refine card_le_one.mpr fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    exact includeV_inj' (Option.some.inj (ha.2.symm.trans hb.2))
  · simp [hc]

theorem ite_or_le (a b c : Prop) [Decidable a] [Decidable b] [Decidable c]
    [Decidable ((a ∨ b) ∨ c)] :
    (if (a ∨ b) ∨ c then 1 else 0) ≤ ((if a then 1 else 0) + if b then 1 else 0) +
      if c then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

omit [Fintype R] in
theorem deg_le_ends {S : Finset R} (occ : ℕ → Option (Vertex R)) (u : Vertex R) :
    ∀ π : List (ℕ × ℕ),
    (∑ y : Vertex ↥S, if (∃ p ∈ π, (occ p.1 = some u ∧ occ p.2 = some (includeV y)) ∨
        (occ p.2 = some u ∧ occ p.1 = some (includeV y))) then 1 else 0) ≤
      (π.map fun p => (if occ p.1 = some u then 1 else 0) + if occ p.2 = some u then 1 else 0).sum
  | [] => by simp
  | p :: π => by
    have ih := deg_le_ends (S := S) occ u π
    have a1 := sum_one_occ (S := S) (occ p.2) (occ p.1 = some u)
    have a2 := sum_one_occ (S := S) (occ p.1) (occ p.2 = some u)
    rw [List.map_cons, List.sum_cons]
    refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add a1 a2) ih)
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    simp only [List.mem_cons, exists_eq_or_imp]
    exact ite_or_le _ _ _

theorem ends_eq (n : ℕ) (i : ℕ → ℕ) : ∀ π : List (ℕ × ℕ), (∀ p ∈ π, p.1 < n ∧ p.2 < n) →
    (π.map fun p => i p.1 + i p.2).sum = ∑ s ∈ range n, i s * cnt π s
  | [], _ => by simp [cnt]
  | p :: π, h => by
    have ih := ends_eq n i π fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    have e : ∀ s, cnt (p :: π) s = ((if p.1 = s then 1 else 0) + if p.2 = s then 1 else 0) +
        cnt π s := fun s => by
      simp [cnt]
    simp only [e, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range, hp.1,
      hp.2, ite_true]
    rw [List.map_cons, List.sum_cons, ih]

omit [Fintype R] in
theorem Frame.contacts_ge {D : Finset R} {n : ℕ} {occ : ℕ → Option (Vertex R)}
    {L : ℕ → Finset (Vertex R)}
    (F : Frame G D n occ L) (u : Vertex R) :
    ∑ s ∈ range n, (if occ s = some u then 1 else 0) * (L s).card ≤ contacts G D u := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, ← card_biUnion]
  · unfold contacts
    rw [← card_filter]
    refine le_trans (card_le_card ?_) (card_image_le (f := includeV))
    intro y hy
    simp only [mem_biUnion, mem_filter, mem_range] at hy
    obtain ⟨s, ⟨hs, ho⟩, hys⟩ := hy
    obtain ⟨h1, h2⟩ := F.inc s hs u y ho hys
    exact mem_image.mpr ⟨(⟨y.1, h1⟩, y.2), mem_filter.mpr ⟨mem_univ _, h2⟩, rfl⟩
  · intro s hs t ht hst
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hs ht
    rw [Function.onFun, disjoint_left]
    exact fun y h1 h2 => hst (F.uniq s hs.1 t ht.1 u y hs.2 ht.2 h1 h2)

/-- The pairing `π` as a move of the deletion of `D`. -/
def Frame.move {D : Finset R} {n : ℕ} {occ : ℕ → Option (Vertex R)} {L : ℕ → Finset (Vertex R)}
    (F : Frame G D n occ L) (π : List (ℕ × ℕ)) (hπ : PairOK n L π) : Move G D where
  add := PAdd D occ π
  symm := fun ⟨h, p, hp, e⟩ => ⟨h.symm, p, hp, e.symm.imp And.symm And.symm⟩
  cross := fun h => h.1
  budget := fun x => by
    refine le_trans ?_ (F.contacts_ge (includeV x))
    refine le_trans (le_trans (sum_le_sum fun y _ => ?_) (deg_le_ends (S := Dᶜ) occ (includeV x) π))
      ?_
    · by_cases h : PAdd D occ π x y
      · rw [ite_eq_left h, ite_eq_left h.2]
      · rw [ite_eq_right h]; exact Nat.zero_le _
    · rw [ends_eq n (fun s => if occ s = some (includeV x) then 1 else 0) π hπ.1]
      exact sum_le_sum fun s hs => Nat.mul_le_mul_left _ (hπ.2 s (mem_range.mp hs))

/-- The slot `s` holds a selected label. -/
def Act (occ : ℕ → Option (Vertex R)) (z : Choice R) (s : ℕ) : Prop :=
  ∃ v, occ s = some v ∧ z v.1 = v.2

/-- The mask of the active slots. -/
def actM (occ : ℕ → Option (Vertex R)) (n : ℕ) (z : Choice R) : ℕ := Nat.ofBits fun i : Fin n =>
  decide (Act occ z i)

omit [Fintype R] in
theorem actM_lt (occ : ℕ → Option (Vertex R)) (n : ℕ) (z : Choice R) : actM occ n z < 2 ^ n :=
  Nat.ofBits_lt_two_pow _

omit [Fintype R] in
theorem testBit_actM {occ : ℕ → Option (Vertex R)} {n s : ℕ} (z : Choice R) (hs : s < n) :
    (actM occ n z).testBit s = true ↔ Act occ z s := by
  unfold actM
  rw [Nat.testBit_ofBits_lt _ _ hs, decide_eq_true_iff]

theorem glue_out {D : Finset R} (x : Choice ↥(Dᶜ)) (y : Choice ↥D) {r : R} (h : r ∉ D) :
    glue D x y r = x ⟨r, mem_compl.mpr h⟩ := dite_eq_right h

theorem glue_in {D : Finset R} (x : Choice ↥(Dᶜ)) (y : Choice ↥D) {r : R} (h : r ∈ D) :
    glue D x y r = y ⟨r, h⟩ := dite_eq_left h

section
variable {D : Finset R} {n : ℕ} {occ : ℕ → Option (Vertex R)} {L : ℕ → Finset (Vertex R)}

theorem Frame.act_glue (F : Frame G D n occ L) (x : Choice ↥(Dᶜ)) (y y' : Choice ↥D) (s : ℕ) :
    Act occ (glue D x y) s ↔ Act occ (glue D x y') s := by
  unfold Act
  refine exists_congr fun v => and_congr_right fun h => ?_
  rw [glue_out x y (F.out s v h), glue_out x y' (F.out s v h)]

theorem Frame.actM_glue (F : Frame G D n occ L) (x : Choice ↥(Dᶜ)) (y y' : Choice ↥D) :
    actM occ n (glue D x y) = actM occ n (glue D x y') := by
  unfold actM
  congr 1
  funext i
  exact decide_eq_decide.mpr (F.act_glue x y y' i)

/-- The legal completions of an outside choice. -/
theorem Frame.legal_glue (F : Frame G D n occ L) {x : Choice ↥(Dᶜ)} (hx : OutLegal G D x)
    (y : Choice ↥D) :
    Legal G (glue D x y) ↔ (∀ r r' : ↥D, ¬ G.adj (r.1, y r) (r'.1, y r')) ∧
      ∀ s < n, Act occ (glue D x y) s → ∀ r : ↥D, (r.1, y r) ∉ L s := by
  constructor
  · intro h
    refine ⟨fun r r' e => h r.1 r'.1 ?_, fun s hs ⟨v, hv, hz⟩ r hr => h v.1 r.1 ?_⟩
    · rw [glue_in x y r.2, glue_in x y r'.2]; exact e
    · rw [hz, glue_in x y r.2]; exact (F.inc s hs v _ hv hr).2
  · rintro ⟨h1, h2⟩ i j e
    have key : ∀ i j, i ∉ D → j ∈ D → ¬ G.adj (i, glue D x y i) (j, glue D x y j) := by
      intro i j hi hj e
      obtain ⟨s, hs, ho, hl⟩ := F.cover _ _ hi hj e
      refine h2 s hs ⟨_, ho, rfl⟩ ⟨j, hj⟩ ?_
      rw [glue_in x y hj] at hl
      exact hl
    by_cases hi : i ∈ D <;> by_cases hj : j ∈ D
    · rw [glue_in x y hi, glue_in x y hj] at e
      exact h1 ⟨i, hi⟩ ⟨j, hj⟩ e
    · exact key j i hj hi (G.symm e)
    · exact key i j hi hj e
    · rw [glue_out x y hi, glue_out x y hj] at e
      exact hx ⟨i, _⟩ ⟨j, _⟩ e

theorem Frame.surv (F : Frame G D n occ L) {π : List (ℕ × ℕ)} (hπ : PairOK n L π)
    (hd : ∀ p ∈ π, ∀ v, occ p.1 = some v → occ p.2 ≠ some v) {x : Choice ↥(Dᶜ)}
    (h : Legal (rewire (F.move π hπ)) x) (y : Choice ↥D) :
      survB π (actM occ n (glue D x y)) = true := by
  unfold survB
  rw [List.all_eq_true]
  intro p hp
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro hb
  rw [Bool.and_eq_true, testBit_actM _ (hπ.1 p hp).1, testBit_actM _ (hπ.1 p hp).2] at hb
  obtain ⟨⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩ := hb
  have ou := F.out _ _ hu
  have ov := F.out _ _ hv
  rw [glue_out x y ou] at eu
  rw [glue_out x y ov] at ev
  have hne : u.1 ≠ v.1 := by
    intro e
    refine hd p hp u hu ?_
    rw [hv]
    refine congrArg some (Prod.ext e.symm ?_)
    rw [← eu, ← ev]
    congr 1
    exact Subtype.ext e.symm
  refine h ⟨u.1, mem_compl.mpr ou⟩ ⟨v.1, mem_compl.mpr ov⟩
    (Or.inr ⟨fun e => hne (congrArg Subtype.val e), p, hp, Or.inl ⟨?_, ?_⟩⟩)
  · rw [hu, eu]; rfl
  · rw [hv, ev]; rfl

/-- **From the finite checks to the fee.** `f` is the number of completions, `Φ` the charge, both
from the active slots. -/
theorem fee_of_frame (F : Frame G D n occ L) (l : List (ℕ × List (ℕ × ℕ)))
    (hl : ∀ q ∈ l, PairOK n L q.2)
    (hd : ∀ q ∈ l, ∀ p ∈ q.2, ∀ v, occ p.1 = some v → occ p.2 ≠ some v)
    (hD0 : D.Nonempty) (hD2 : D.card ≤ 2) (hD : D.card < Fintype.card R) (hst : Stable G)
    (charge : Choice R → ℤ) (c : ℤ) (hc : 0 < c)
      (f : ℕ → ℕ) (Φ : ℕ → ℤ)
    (hext : ∀ x y, OutLegal G D x → Delete.ext G D x = f (actM occ n (glue D x y)))
    (hch : ∀ z, Legal G z → charge z = Φ (actM occ n z))
    (hfin : ∀ m < 2 ^ n, 2 ^ D.card * (wsurv l m : ℤ) ≤ wtot l * f m + f m * (c * Φ m)) :
    0 ≤ ∑ x ∈ legal G, charge x := by
  refine nonneg_of_mul_nonneg_right (a := c) ?_ hc
  rw [mul_sum]
  refine sum_charge_nonneg_weighted (ι := Fin l.length) (fun i => l[i.1].1)
    (fun i => F.move l[i.1].2 (hl _ (List.getElem_mem _))) hD0 hD2 hD hst (fun x => c * charge x)
      fun x hx => ?_
  let y0 : Choice ↥D := fun _ => 0
  have e1 : ∑ y ∈ univ.filter (fun y : Choice ↥D => Legal G (glue D x y)), c * charge (glue D x y) =
      f (actM occ n (glue D x y0)) * (c * Φ (actM occ n (glue D x y0))) := by
    rw [sum_congr rfl fun y hy => by rw [hch _ (mem_filter.mp hy).2, F.actM_glue x y y0],
      sum_const, nsmul_eq_mul,
      ← hext x y0 hx]
    unfold Delete.ext
    rw [Fintype.card_subtype]
  have e2 : ∑ i : Fin l.length, l[i.1].1 = wtot l := Fin.sum_univ_fun_getElem l fun q => q.1
  have e3 :
      (∑ i : Fin l.length, if Legal (rewire (F.move l[i.1].2 (hl _ (List.getElem_mem _)))) x
      then l[i.1].1 else 0) ≤
      wsurv l (actM occ n (glue D x y0)) := by
    unfold wsurv
    rw [← Fin.sum_univ_fun_getElem l fun q =>
      if survB q.2 (actM occ n (glue D x y0)) then q.1 else 0]
    refine sum_le_sum fun i _ => ?_
    by_cases h : Legal (rewire (F.move l[i.1].2 (hl _ (List.getElem_mem _)))) x
    · rw [ite_eq_left h, ite_eq_left (F.surv _ (hd _ (List.getElem_mem _)) h y0)]
    · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [e1, e2, hext x y0 hx]
  have h3 := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr e3) (by positivity : (0 : ℤ) ≤ 2 ^ D.card)
  have h4 := hfin _ (actM_lt occ n (glue D x y0))
  linarith

end

/-! ## Listing a small set -/

omit [Fintype R] in
theorem nth_mem {s : Finset (Vertex R)} {i : ℕ} {v : Vertex R}
    (h : s.toList[i]? = some v) : v ∈ s :=
  mem_toList.mp (List.mem_of_getElem? h)

omit [Fintype R] in
theorem exists_nth {s : Finset (Vertex R)} {k : ℕ} (hk : s.card ≤ k) {v : Vertex R} (h : v ∈ s) :
    ∃ i < k, s.toList[i]? = some v := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp (mem_toList.mpr h)
  refine ⟨i, ?_, by rw [List.getElem?_eq_getElem hi, e]⟩
  rw [length_toList] at hi
  omega

omit [Fintype R] in
theorem nth_inj {s : Finset (Vertex R)} {i j : ℕ} {v : Vertex R} (h : s.toList[i]? = some v)
    (h' : s.toList[j]? = some v) :
    i = j := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨hj, e'⟩ := List.getElem?_eq_some_iff.mp h'
  exact (s.nodup_toList.getElem_inj_iff).mp (e.trans e'.symm)

end DegreeTwo.Entropy

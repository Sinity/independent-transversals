import Target

/-!
# Statement audit (not part of the ten modules)

Restatements written from the text, with every notion spelled out, and
derived from the theorems of `Main`. If a definition in the development meant something else, these
derivations would fail. `stitch_theorem` is the written forest theorem with a separate
label set for every row, which the original development left to the text.
-/

open Finset
open scoped Classical

/-- The forest theorem for `2d` equal labels, without any definition of the development. The
adjacency of rows, the marginals and the conflict count are written out. -/
theorem Audit.forest_theorem {I : Type*} [Fintype I] (d : ℕ) (hd : 1 ≤ d)
    (G : SimpleGraph (I × Fin (2 * d)))
    (rows : ∀ v w, G.Adj v w → v.1 ≠ w.1)
    (deg : ∀ v, (univ.filter fun w => G.Adj v w).card ≤ d)
    (R : SimpleGraph I) (hR : ∀ i j, R.Adj i j ↔ ∃ a b, G.Adj (i, a) (j, b)) (forest : R.IsAcyclic) :
    ∃ P : (I → Fin (2 * d)) → ℝ, (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1 ∧
      (∀ z, 0 < P z → ∀ i j, ¬ G.Adj (i, z i) (j, z j)) ∧
      ∀ S : Finset I, S ≠ ∅ → (d : ℝ) ^ S.card *
        ∑ y : S → Fin (2 * d), (∑ z ∈ univ.filter fun z => ∀ i : S, z i = y i, P z) ^ 2 ≤ 1 / 2 := by
  have e : Thick.rowsOf G = R := by
    ext i j
    rw [hR]
    exact ⟨fun h => h.2, fun ⟨a, b, h⟩ => ⟨rows _ _ h, a, b, h⟩⟩
  obtain ⟨P, h0, h1, h2, h3⟩ := Thick.forest_law hd G (fun i a b h => rows _ _ h rfl) (fun v => by
    have h : G.neighborSet v = ((univ.filter fun w => G.Adj v w : Finset _) : Set _) := by
      ext w; simp
    rw [h, Set.ncard_coe_finset]; exact deg v) (e ▸ forest)
  refine ⟨P, h0, h1, fun z hz => h2 z hz.ne', fun S hS => ?_⟩
  have h := h3 S (nonempty_of_ne_empty hS)
  have m : ∀ y : S → Fin (2 * d), Thick.marginal P S y
      = ∑ z ∈ univ.filter fun z => ∀ i : S, z i = y i, P z := fun y => by
    unfold Thick.marginal
    rw [sum_filter]
    exact sum_congr rfl fun z _ => by simp only [funext_iff]
  simp only [m] at h
  exact h

/-- The restriction to nonempty `S` is needed: for `S = ∅` the energy of every law is `1`. -/
theorem Audit.empty_energy {I : Type*} [Fintype I] {d : ℕ} (P : (I → Fin (2 * d)) → ℝ)
    (h : ∑ z, P z = 1) : (d : ℝ) ^ (∅ : Finset I).card *
      ∑ y : (∅ : Finset I) → Fin (2 * d), Thick.marginal P ∅ y ^ 2 = 1 := by
  have m : ∀ y : (∅ : Finset I) → Fin (2 * d), Thick.marginal P ∅ y = 1 := fun y => by
    unfold Thick.marginal
    rw [← h]
    exact sum_congr rfl fun z _ => ite_eq_left (Subsingleton.elim _ _)
  simp [m]

namespace Audit
variable {I : Type*} [Fintype I] {L : I → Type*} [∀ i, Fintype (L i)]

/-- **Theorem 1 of the paper**, with masses `μ = 2ν`. Every row `i` has its own finite set `L i` of labels with
positive masses of sum two. Every label forbids total mass at most one in the other rows. If the
row graph is a forest, one law on the legal words has the marginals `μ/2` and satisfies
`∑ P_S² / μ_S ≤ 1/2` for every nonempty `S`. -/
theorem stitch_theorem (μ : ∀ i, L i → ℝ) (pos : ∀ i a, 0 < μ i a) (two : ∀ i, ∑ a, μ i a = 2)
    (G : SimpleGraph (Σ i, L i)) (rows : ∀ v w, G.Adj v w → v.1 ≠ w.1)
    (load : ∀ v, ∑ w, (if G.Adj v w then μ w.1 w.2 else 0) ≤ 1)
    (R : SimpleGraph I) (hR : ∀ i j, R.Adj i j ↔ ∃ a b, G.Adj ⟨i, a⟩ ⟨j, b⟩) (forest : R.IsAcyclic) :
    ∃ P : (∀ i, L i) → ℝ, (∀ z, 0 ≤ P z) ∧ ∑ z, P z = 1 ∧
      (∀ z, 0 < P z → ∀ i j, ¬ G.Adj ⟨i, z i⟩ ⟨j, z j⟩) ∧
      (∀ i a, ∑ z ∈ univ.filter fun z => z i = a, P z = μ i a / 2) ∧
      ∀ S : Finset I, S ≠ ∅ →
        ∑ x : ∀ i : S, L i, (∑ z ∈ univ.filter fun z => ∀ i : S, z i = x i, P z) ^ 2
          / ∏ i : S, μ i (x i) ≤ 1 / 2 := by
  let α : I → (Σ i, L i) → ℝ := fun i x => if x.1 = i then μ x.1 x.2 / 2 else 0
  have α0 : ∀ i x, 0 ≤ α i x := fun i x => by
    change 0 ≤ if x.1 = i then μ x.1 x.2 / 2 else 0
    split_ifs
    · exact (half_pos (pos _ _)).le
    · exact le_rfl
  have αs : ∀ i (a : L i), α i ⟨i, a⟩ = μ i a / 2 := fun i a => ite_eq_left rfl
  let S : Thick.Sys I (Σ i, L i) :=
    { α := α
      α0 := α0
      α1 := fun i => by
        rw [Fintype.sum_sigma, sum_eq_single i]
        · simp only [αs]
          rw [← sum_div, two]; norm_num
        · intro j _ hj
          exact sum_eq_zero fun a _ => ite_eq_right hj
        · exact fun h => absurd (mem_univ _) h
      C := fun i x j y => x.1 = i ∧ y.1 = j ∧ G.Adj x y
      symm := fun _ _ _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩
      irr := fun _ _ _ h => rows _ _ h.2.2 (h.1.trans h.2.1.symm)
      load := fun i x => by
        rw [sum_comm]
        have fin : ∑ y : (Σ i, L i), (if G.Adj x y then μ y.1 y.2 else 0) / 2 ≤ 1 / 2 := by
          rw [← sum_div]
          linarith [load x]
        refine (sum_le_sum fun y _ => ?_).trans fin
        rw [sum_eq_single y.1]
        · have hy := (half_pos (pos y.1 y.2)).le
          by_cases h : G.Adj x y
          · by_cases hx : x.1 = i
            · simp [h, hx, α]
            · simp [h, hx, hy]
          · simp [h]
        · intro j _ hj
          simp [Ne.symm hj]
        · exact fun h => absurd (mem_univ _) h }
  have hS : S.rowGraph.IsAcyclic := by
    refine forest.anti ?_
    rintro i j ⟨⟨i', a⟩, ⟨j', b⟩, h1, h2, h⟩
    change i' = i at h1
    change j' = j at h2
    subst h1; subst h2
    exact (hR _ _).2 ⟨a, b, h⟩
  obtain ⟨Q, q0, q1, q2, q3, q4⟩ := Thick.mass_law S hS
  -- words of the disjoint union that do not use foreign labels
  let e : (∀ i, L i) → (I → Σ i, L i) := fun z i => ⟨i, z i⟩
  have inj : Function.Injective e := fun z z' h => funext fun i =>
    eq_of_heq (Sigma.mk.inj (congrFun h i)).2
  have supp : ∀ w, w ∉ Set.range e → Q w = 0 := fun w hw => by
    by_contra hQ
    refine hw ?_
    have own : ∀ i, (w i).1 = i := fun i => by
      by_contra hi
      have h := q3 i (w i)
      have h' : S.α i (w i) = 0 := ite_eq_right hi
      rw [h', sum_eq_zero_iff_of_nonneg fun z _ => by split_ifs <;> simp [q0]] at h
      exact hQ (by simpa using h w (mem_univ _))
    refine ⟨fun i => own i ▸ (w i).2, funext fun i => ?_⟩
    exact Sigma.ext (own i).symm (by simp [e])
  have push : ∀ (p : (∀ i, L i) → Prop) (q : (I → Σ i, L i) → Prop), (∀ z, p z ↔ q (e z)) →
      ∑ z ∈ univ.filter p, Q (e z) = ∑ w, if q w then Q w else 0 := fun p q hpq => by
    rw [sum_filter]
    exact Fintype.sum_of_injective e inj _ _ (fun w hw => by simp [supp w hw]) fun z => by
      simp only [hpq]
  refine ⟨fun z => Q (e z), fun z => q0 _, ?_, fun z hz i j h => q2 _ hz.ne' i j ⟨rfl, rfl, h⟩,
    fun i a => ?_, fun T hT => ?_⟩
  · rw [← q1]
    exact Fintype.sum_of_injective e inj _ _ supp fun z => rfl
  · have h := push (fun z => z i = a) (fun w => w i = ⟨i, a⟩) fun z => by simp [e]
    refine h.trans (Eq.trans ?_ ((q3 i ⟨i, a⟩).trans (αs i a)))
    exact sum_congr rfl fun w _ => by congr
  · have h := q4 T (nonempty_of_ne_empty hT)
    let eT : (∀ i : T, L i) → (T → Σ i, L i) := fun x i => ⟨i, x i⟩
    have injT : Function.Injective eT := fun x x' h => funext fun i =>
      eq_of_heq (Sigma.mk.inj (congrFun h i)).2
    have m : ∀ x : ∀ i : T, L i, ∑ z ∈ univ.filter (fun z : ∀ i, L i => ∀ i : T, z i = x i), Q (e z)
        = Thick.marginal Q T (eT x) := fun x => by
      have hx : ∀ z : ∀ i, L i, (∀ i : T, z i = x i) ↔ (fun i : T => e z i) = eT x := fun z =>
        ⟨fun h => funext fun i => congrArg (Sigma.mk (i : I)) (h i),
          fun h i => eq_of_heq (Sigma.mk.inj (congrFun h i)).2⟩
      have h := push (fun z => ∀ i : T, z i = x i) (fun w => (fun i : T => w i) = eT x) hx
      refine Eq.trans (by congr) (h.trans ?_)
      unfold Thick.marginal
      exact sum_congr rfl fun w _ => by congr
    have pr : ∀ x : ∀ i : T, L i, ∏ i : T, μ i (x i) = 2 ^ T.card * ∏ i : T, S.α i (eT x i) :=
      fun x => by
        have h2 : ∀ i : T, S.α i (eT x i) = μ i (x i) / 2 := fun i => αs i (x i)
        simp only [h2]
        rw [prod_div_distrib, prod_const, card_univ, Fintype.card_coe]
        field_simp
    have le : ∑ x, Thick.marginal Q T (eT x) ^ 2 / ∏ i : T, S.α i (eT x i)
        ≤ ∑ y : T → Σ i, L i, Thick.marginal Q T y ^ 2 / ∏ i : T, S.α i (y i) := by
      rw [← sum_image (s := univ) (g := eT)
        (f := fun y => Thick.marginal Q T y ^ 2 / ∏ i : T, S.α i (y i)) fun x _ x' _ h => injT h]
      exact sum_le_univ_sum_of_nonneg fun y =>
        div_nonneg (sq_nonneg _) (prod_nonneg fun i _ => α0 _ _)
    have p2 : (0 : ℝ) < 2 ^ T.card := by positivity
    calc _ = (∑ x, Thick.marginal Q T (eT x) ^ 2 / ∏ i : T, S.α i (eT x i)) / 2 ^ T.card := by
          rw [sum_div]
          refine sum_congr rfl fun x _ => ?_
          rw [m, pr, div_div, mul_comm]
      _ ≤ 2 ^ T.card * (1 / 2) / 2 ^ T.card := div_le_div_of_nonneg_right (le.trans h) p2.le
      _ = 1 / 2 := by field_simp

end Audit

#print axioms Audit.forest_theorem
#print axioms Audit.empty_energy
#print axioms Audit.stitch_theorem

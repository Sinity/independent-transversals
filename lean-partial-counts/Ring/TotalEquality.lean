import Ring.Total

/-! # Equality only for the ring -/

open Finset

namespace Ring

open ExactRows ExactRows.System

variable {V : Type} [Fintype V] {n : ℕ} (G : System V n)

open scoped Classical in
/-- The system of the rows in `A`. -/
noncomputable def part (A : Finset (Fin n)) : System {x // G.row x ∈ A} #A where
  row x := A.equivFin ⟨G.row x.1, x.2⟩
  w x := G.w x.1
  pos x := G.pos x.1
  mass i := by
    obtain ⟨⟨j, hj⟩, rfl⟩ := A.equivFin.surjective i
    rw [← G.mass j, ← sum_filter, ← sum_filter]
    refine sum_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
      fun _ _ ↦ rfl
    · simpa [Subtype.ext_iff] using hx
    · have hx := (mem_filter.mp hx).2
      exact ⟨⟨x, hx ▸ hj⟩, by simp [hx], rfl⟩
  edge x y := G.edge x.1 y.1
  sym h := G.sym h
  cross h h' := G.cross h (congrArg Subtype.val (A.equivFin.injective h'))

lemma part_ok (A : Finset (Fin n)) (x y : {x // G.row x ∈ A}) :
    (part G A).ok x y ↔ G.ok x.1 y.1 := by
  refine and_congr (not_congr ?_) Iff.rfl
  change A.equivFin _ = A.equivFin _ ↔ _
  rw [A.equivFin.injective.eq_iff, Subtype.ext_iff]

lemma part_load (A : Finset (Fin n)) (x : {x // G.row x ∈ A}) : (part G A).load x ≤ G.load x.1 := by
  classical
  let ι : {x // G.row x ∈ A} ↪ V := Function.Embedding.subtype _
  have h : (part G A).load x = ∑ y ∈ univ.map ι, if G.edge x.1 y then G.w y else 0 := by
    rw [sum_map, System.load]
    exact sum_congr rfl fun y _ ↦ if_congr Iff.rfl rfl rfl
  rw [h, System.load]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦ ?_
  split_ifs
  exacts [G.pos y, le_rfl]

/-- Without conflicts between `A` and the other rows, the choices are independent. -/
lemma mul_le_Q (A : Finset (Fin n)) (h : ∀ x y, G.row x ∈ A → G.row y ∈ Aᶜ → ¬ G.edge x y) {t : ℝ}
    (ht : 0 ≤ t) : Q (part G A) t * Q (part G Aᶜ) t ≤ Q G t := by
  classical
  let ι (A : Finset (Fin n)) : {x // G.row x ∈ A} ↪ V := Function.Embedding.subtype _
  have mem (A : Finset (Fin n)) (s : Finset {x // G.row x ∈ A}) (x : V) (hx : x ∈ s.map (ι A)) :
      G.row x ∈ A := by
    obtain ⟨y, -, rfl⟩ := mem_map.mp hx
    exact y.2
  have hd (s : Finset {x // G.row x ∈ A}) (s' : Finset {x // G.row x ∈ Aᶜ}) :
      Disjoint (s.map (ι A)) (s'.map (ι Aᶜ)) :=
    disjoint_left.mpr fun x hx hx' ↦ mem_compl.mp (mem _ _ x hx') (mem _ _ x hx)
  have hok (A : Finset (Fin n)) (s : Finset {x // G.row x ∈ A}) (hs : (s : Set _).Pairwise (part G A).ok) :
      ((s.map (ι A) : Finset V) : Set V).Pairwise G.ok := by
    rw [coe_map, Set.InjOn.pairwise_image (ι A).injective.injOn]
    exact fun x hx y hy hxy ↦ (part_ok G A x y).mp (hs hx hy hxy)
  let φ : Finset {x // G.row x ∈ A} × Finset {x // G.row x ∈ Aᶜ} → Finset V := fun a ↦
    a.1.map (ι A) ∪ a.2.map (ι Aᶜ)
  have hφ : Function.Injective φ := by
    intro a b e
    have f1 (s : Finset {x // G.row x ∈ A}) (s' : Finset {x // G.row x ∈ Aᶜ}) :
        (φ (s, s')).filter (fun x ↦ G.row x ∈ A) = s.map (ι A) := by
      rw [filter_union, filter_true_of_mem (mem _ _),
        filter_false_of_mem fun x hx ↦ mem_compl.mp (mem _ _ x hx), union_empty]
    have f2 (s : Finset {x // G.row x ∈ A}) (s' : Finset {x // G.row x ∈ Aᶜ}) :
        (φ (s, s')).filter (fun x ↦ G.row x ∉ A) = s'.map (ι Aᶜ) := by
      rw [filter_union, filter_false_of_mem fun x hx ↦ not_not.mpr (mem _ _ x hx),
        filter_true_of_mem fun x hx ↦ mem_compl.mp (mem _ _ x hx), empty_union]
    refine Prod.ext (map_injective (ι A) ?_) (map_injective (ι Aᶜ) ?_)
    · rw [← f1 a.1 a.2, ← f1 b.1 b.2]; exact congrArg _ e
    · rw [← f2 a.1 a.2, ← f2 b.1 b.2]; exact congrArg _ e
  rw [Q, Q, sum_mul_sum, ← sum_product']
  calc _ = ∑ a ∈ _, ∏ x ∈ φ a, t * G.w x := sum_congr rfl fun a _ ↦ by
        rw [prod_union (hd _ _), prod_map, prod_map]; rfl
    _ = ∑ s ∈ _, ∏ x ∈ s, t * G.w x := (sum_image (f := fun s ↦ ∏ x ∈ s, t * G.w x)
        fun a _ b _ e ↦ hφ e).symm
    _ ≤ Q G t := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ ↦
        prod_nonneg fun x _ ↦ mul_nonneg ht (G.pos x)
      intro s hs
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
      obtain ⟨h1, h2⟩ := mem_product.mp ha
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [coe_union, Set.pairwise_union]
      refine ⟨hok _ _ (mem_filter.mp h1).2, hok _ _ (mem_filter.mp h2).2, fun x hx y hy _ ↦ ?_⟩
      have hx := mem _ _ x hx
      have hy := mem _ _ y hy
      have ne : G.row x ≠ G.row y := fun e ↦ mem_compl.mp hy (e ▸ hx)
      exact ⟨⟨ne, h x y hx hy⟩, ne.symm, fun e ↦ h x y hx hy (G.sym e)⟩

lemma ringQ_mul {a b : ℕ} {t : ℝ} (ht : 0 < t) : ringQ (a + b) t < ringQ a t * ringQ b t := by
  have h1 : 1 < √(1 + 4 * t) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have h2 : 0 < (√(1 + 4 * t) - 1) / 2 := by linarith
  have h3 : 0 < (1 + √(1 + 4 * t)) / 2 := by linarith
  have h4 := add_pos (mul_pos (pow_pos h2 (2 * a)) (pow_pos h3 (2 * b)))
    (mul_pos (pow_pos h3 (2 * a)) (pow_pos h2 (2 * b)))
  rw [ringQ, ringQ, ringQ, mul_add, pow_add, pow_add]
  linarith

lemma Q_relabel (e : Equiv.Perm (Fin n)) (t : ℝ) : Q (relabel G e) t = Q G t := by
  classical
  rw [Q_eq_sum, Q_eq_sum]
  exact sum_congr rfl fun k _ ↦ by rw [T_relabel]

variable {G}

theorem RingLike.Q_eq [NeZero n] (h : RingLike G) {t : ℝ} (ht : 0 ≤ t) : Q G t = ringQ n t := by
  obtain ⟨e, up, h⟩ := h
  rw [← Q_relabel G e, Q_sqrt h ht, ringQ]

/-- **Equality in the comparison of total weights.** Suppose that the bound for single rows holds for all
activities up to `t₀`. For `n ≥ 3` rows and loads at most one, the total weight at `t₀` equals that of the
ring with `n` rows exactly if the system is a split ring, up to the order of the rows and labels of weight
zero. -/
theorem total_eq_iff [NeZero n] (hn : 3 ≤ n) (hd : ∀ x, G.load x ≤ 1) {t₀ : ℝ} (h0 : 0 < t₀)
    (H : ∀ s, 0 < s → s ≤ t₀ → RowBound s) : Q G t₀ = ringQ n t₀ ↔ RingLike G := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h.Q_eq h0.le⟩
  have hT : Tight G := (three_eq_iff hn hd).mp (T_of_eq H G hd (by omega) h0 h hn)
  refine ringLike_of_connected hT hn fun A hA hcl ↦ ?_
  by_contra hne
  have hB : (Aᶜ).Nonempty := by
    rw [nonempty_iff_ne_empty]
    exact fun e ↦ hne (compl_eq_empty_iff A |>.mp e)
  let G' := relabel G 1
  have hd' (x) : G'.load x ≤ 1 := (load_relabel 1 x).trans_le (hd x.1)
  have hlow (B : Finset (Fin n)) (hB : B.Nonempty) : ringQ #B t₀ ≤ Q (part G' B) t₀ :=
    total_ge H _ (fun x ↦ (part_load G' B x).trans (hd' x.1)) (card_pos.mpr hB) h0.le le_rfl
  have h1 := mul_le_Q G' A (fun x y hx hy e ↦ mem_compl.mp hy
    (hcl _ hx _ ⟨x.1, y.1, x.2, y.2, rfl, rfl, e⟩)) h0.le
  have h2 := ringQ_mul (a := #A) (b := #(Aᶜ)) h0
  rw [card_add_card_compl, Fintype.card_fin, ← h, ← Q_relabel G 1] at h2
  have h3 := mul_le_mul (hlow A hA) (hlow _ hB)
    (add_nonneg ((even_two_mul _).pow_nonneg _) ((even_two_mul _).pow_nonneg _)) (Q_pos _ h0.le).le
  linarith

/-- **Equality for three rows, connected systems.** No hypothesis about single rows is needed. -/
theorem three_eq_iff_ring [DecidableEq V] [NeZero n] (hn : 3 ≤ n) (hd : ∀ x, G.load x ≤ 1)
    (hc : Connected G) : G.T 3 = ringValue n 3 ↔ RingLike G :=
  ⟨fun h ↦ ringLike_of_connected ((three_eq_iff hn hd).mp h) hn hc, fun h ↦ h.T_eq hn⟩

end Ring

import Marks.Defs
import Marks.Identity.Sound
import Marks.Identity.Check

/-! # Terms and counts of placements -/

open Finset

namespace Marks.Identity

/-- The permutations with prescribed values. -/
lemma card_perms {k : ℕ} (r y : Fin k → Fin 8) (h : ∀ i j, y i = y j ↔ r i = r j) :
    #{σ : Equiv.Perm (Fin 8) | ∀ i, σ (r i) = y i} = (8 - #(univ.image r)).factorial := by
  classical
  let f : {a // a ∈ Set.range r} → {b // b ∈ Set.range y} := fun a ↦ ⟨y a.2.choose, _, rfl⟩
  have hf (i : Fin k) : (f ⟨r i, i, rfl⟩).1 = y i :=
    (h _ _).mpr (Exists.choose_spec (⟨i, rfl⟩ : r i ∈ Set.range r))
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ e
      have := congrArg Subtype.val e
      rw [hf, hf, h] at this
      exact Subtype.ext this
    · rintro ⟨_, i, rfl⟩
      exact ⟨⟨r i, i, rfl⟩, Subtype.ext (hf i)⟩
  let τ : Equiv.Perm (Fin 8) := (Equiv.ofBijective f hb).extendSubtype
  have hτ (i : Fin k) : τ (r i) = y i :=
    (Equiv.extendSubtype_apply_of_mem (Equiv.ofBijective f hb) (r i) ⟨i, rfl⟩).trans (hf i)
  have h1 : #{σ : Equiv.Perm (Fin 8) | ∀ i, σ (r i) = y i} =
      #{σ : Equiv.Perm (Fin 8) | ∀ a, ¬ a ∉ univ.image r → σ a = a} := by
    refine card_equiv (Equiv.mulLeft τ⁻¹) fun σ ↦ ?_
    simp only [mem_filter, mem_univ, true_and, not_not, mem_image, Equiv.coe_mulLeft,
      forall_exists_index, forall_apply_eq_imp_iff, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, hτ]
  rw [h1, ← Fintype.card_subtype, ← Fintype.card_congr
    (Equiv.Perm.subtypeEquivSubtypePerm fun a ↦ a ∉ univ.image r), Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

section
variable {S : Sys 8 Bool} {t : List ℕ} {g : Port ≃ Port}

/-- The factor of a label is one if it has no conflict and zero otherwise. -/
lemma factor (hS : S.HalfMatching) (x : Port) [Decidable (∃ y, S.edge x y)] :
    1 - 2 * S.load x = if ∃ y, S.edge x y then 0 else 1 := by
  classical
  have h : S.load x = ∑ y : Port, if S.edge x y then 1 / 2 else 0 := by
    rw [Sys.load, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun v _ ↦ by rw [hS.half]
  rw [h]
  split_ifs with hy
  · obtain ⟨y, hy⟩ := hy
    rw [Fintype.sum_eq_single y fun z hz ↦ ite_eq_right fun e ↦ hz (hS.matching _ _ _ e hy),
      ite_eq_left hy]
    norm_num
  · rw [sum_eq_zero fun y _ ↦ ite_eq_right fun e ↦ hy ⟨y, e⟩]
    norm_num

lemma matching_edge (hS : S.HalfMatching) : Matching S.edge :=
  ⟨S.symm, S.cross, fun e f ↦ hS.matching _ _ _ e f⟩

/-- The value of a term by the number of placements. -/
theorem val_eq (hS : S.HalfMatching) (hg : Rows g) (hR : ∀ x y, S.edge (g x) (g y) ↔ adj t x y = true)
    (T : Term 8) (c : ℕ → Port → Bool) (C : ℕ → ℕ → ℕ)
    (hc : ∀ (i : Fin T.k) q, c i q = true ↔ (∃ l, T.mark l = i) → ∀ y, ¬ S.edge (g q) y)
    (hC : ∀ i j : Fin T.k, i < j → (T.row i = T.row j ∧ C i j = 0 ∧ (i, j) ∉ T.pattern) ∨
      (T.row i ≠ T.row j ∧ C i j = 1 ∧ (i, j) ∉ T.pattern) ∨
      (T.row i ≠ T.row j ∧ C i j = 2 ∧ (i, j) ∈ T.pattern)) :
    S.val T = (8 - #(univ.image T.row)).factorial * W t T.k c C / 2 ^ T.k / (8).factorial := by
  classical
  let G : (Fin T.k → Port) → Prop := fun x ↦ (∀ i : Fin T.k, c i (x i) = true) ∧
    ∀ i j : Fin T.k, i < j → rel t (C i j) (x i) (x j) = true
  let X : Equiv.Perm (Fin 8) × (Fin T.k → Bool) → Fin T.k → Port := fun a i ↦
    g.symm (a.1 (T.row i), a.2 i)
  have hX (a i) : g (X a i) = (a.1 (T.row i), a.2 i) := g.apply_symm_apply _
  have hrow (a i j) : (X a i).1 = (X a j).1 ↔ T.row i = T.row j := by
    rw [← hg, hX, hX]; exact a.1.injective.eq_iff
  have h1 (σ : Equiv.Perm (Fin 8)) : S.valAt T σ = ∑ v, if G (X (σ, v)) then (1 / 2) ^ T.k else 0 := by
    refine sum_congr rfl fun v _ ↦ ?_
    have e1 : ∏ i, S.p (σ (T.row i)) (v i) = (1 / 2) ^ T.k := by
      rw [prod_congr rfl fun i _ ↦ hS.half _ _, prod_const, card_univ, Fintype.card_fin]
    have e2 : (∏ l, (1 - 2 * S.load (σ (T.row (T.mark l)), v (T.mark l)))) =
        if ∀ i : Fin T.k, c i (X (σ, v) i) = true then 1 else 0 := by
      rw [prod_congr rfl fun l _ ↦ factor hS _]
      split_ifs with h
      · refine prod_eq_one fun l _ ↦ ite_eq_right ?_
        rintro ⟨y, hy⟩
        refine (hc _ _).mp (h (T.mark l)) ⟨l, rfl⟩ y ?_
        rw [hX]; exact hy
      · push Not at h
        obtain ⟨i, hi⟩ := h
        rw [Ne, hc] at hi
        push Not at hi
        obtain ⟨⟨l, rfl⟩, y, hy⟩ := hi
        refine prod_eq_zero (mem_univ l) (ite_eq_left ⟨y, ?_⟩)
        rw [hX] at hy; exact hy
    have e3 : (∀ i j, i < j → (S.edge (σ (T.row i), v i) (σ (T.row j), v j) ↔ (i, j) ∈ T.pattern)) ↔
        ∀ i j : Fin T.k, i < j → rel t (C i j) (X (σ, v) i) (X (σ, v) j) = true := by
      refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun hij ↦ ?_
      have a1 := hR (X (σ, v) i) (X (σ, v) j)
      rw [hX, hX] at a1
      have a2 := hrow (σ, v) i j
      rw [a1]
      rcases hC i j hij with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
      · have : ¬ adj t (X (σ, v) i) (X (σ, v) j) = true := fun h ↦
          S.cross (a1.mpr h) (congrArg σ b1)
        simp [b2, b3, rel, a2.mpr b1, this]
      · simp [b2, b3, rel, mt a2.mp b1]
      · simp [b2, b3, rel, mt a2.mp b1]
    rw [e1, e2]
    by_cases g1 : ∀ i : Fin T.k, c i (X (σ, v) i) = true <;>
      by_cases g2 : ∀ i j : Fin T.k, i < j → rel t (C i j) (X (σ, v) i) (X (σ, v) j) = true
    · rw [ite_eq_left (e3.mpr g2), ite_eq_left g1, ite_eq_left ⟨g1, g2⟩]; ring
    · rw [ite_eq_right (mt e3.mp g2), ite_eq_right fun h : G _ ↦ g2 h.2]; ring
    · rw [ite_eq_right g1, ite_eq_right fun h : G _ ↦ g1 h.1]; ring
    · rw [ite_eq_right g1, ite_eq_right fun h : G _ ↦ g1 h.1]; ring
  have h2 : #{a | G (X a)} = W t T.k c C * (8 - #(univ.image T.row)).factorial := by
    rw [card_eq_sum_card_fiberwise (t := univ.filter G) (f := X) fun a ha ↦ by simpa using ha,
      sum_const_nat (m := (8 - #(univ.image T.row)).factorial)]
    · rw [W]
    intro x hx
    have hx := (mem_filter.mp hx).2
    have hlt (i j : Fin T.k) (hij : i < j) : (x i).1 = (x j).1 ↔ T.row i = T.row j := by
      have h3 := hx.2 i j hij
      rcases hC i j hij with ⟨b1, b2, -⟩ | ⟨b1, b2, -⟩ | ⟨b1, b2, -⟩ <;> rw [b2] at h3 <;>
        simp [rel] at h3 <;> simp [b1, h3]
    have hy (i j : Fin T.k) : (g (x i)).1 = (g (x j)).1 ↔ T.row i = T.row j := by
      rw [hg]
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt i j h
      · simp
      · rw [eq_comm, hlt j i h, eq_comm]
    rw [← card_perms T.row (fun i ↦ (g (x i)).1) hy]
    refine card_bij' (fun a _ ↦ a.1) (fun σ _ ↦ (σ, fun i ↦ (g (x i)).2)) ?_ ?_ ?_ ?_
    · intro a ha
      have ha := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_univ _, fun i ↦ by rw [← ha, hX]⟩
    · intro σ hσ
      have hσ := (mem_filter.mp hσ).2
      have e : X (σ, fun i ↦ (g (x i)).2) = x := by
        funext i
        apply g.injective
        rw [hX, hσ]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, e⟩
      rw [e]; exact hx
    · intro a ha
      have ha := (mem_filter.mp ha).2
      refine Prod.ext rfl (funext fun i ↦ ?_)
      change (g (x i)).2 = _
      rw [← ha, hX]
    · intro σ _; rfl
  rw [Sys.val, sum_congr rfl fun σ _ ↦ h1 σ, ← Fintype.sum_prod_type', ← sum_filter, sum_const, h2,
    nsmul_eq_mul, one_div, inv_pow, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul]
  ring

/-- `F` as a number of choices of labels. -/
lemma F_card (hS : S.HalfMatching) [DecidablePred fun v : Fin 8 → Bool ↦ ∀ i j, ¬ S.edge (i, v i) (j, v j)] :
    S.F = #{v : Fin 8 → Bool | ∀ i j, ¬ S.edge (i, v i) (j, v j)} := by
  have h (v : Fin 8 → Bool) : ∏ i, S.p i (v i) = (1 / 2) ^ 8 := by
    rw [prod_congr rfl fun i _ ↦ hS.half _ _, prod_const, card_univ, Fintype.card_fin]
  rw [Sys.F, card_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [h, ← mul_assoc, ← mul_pow, mul_one_div_cancel two_ne_zero, one_pow, one_mul]
  split_ifs <;> simp

/-- `F` by the number of choices. -/
theorem F_eq (hS : S.HalfMatching) (hg : Rows g) (hR : ∀ x y, S.edge (g x) (g y) ↔ adj t x y = true) :
    S.F = W t 8 (fun i q ↦ q.1.val == i) fun _ _ ↦ 1 := by
  classical
  have hi : Function.Injective fun i : Fin 8 ↦ (g (i, false)).1 := fun i j h ↦ (hg _ _).mp h
  let e : Fin 8 ≃ Fin 8 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  have he (i b) : (g (i, b)).1 = e i := (hg (i, b) (i, false)).mpr rfl
  have hs (i b) : (g.symm (e i, b)).1 = i := by
    rw [← hg _ (i, false), g.apply_symm_apply]; rfl
  rw [F_card hS]
  refine congrArg Nat.cast ?_
  unfold W
  refine card_bij' (fun v _ i ↦ g.symm (e i, v (e i))) (fun x _ h ↦ (g (x (e.symm h))).2) ?_ ?_ ?_ ?_
  · intro v hv
    have hv := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_univ _, fun i ↦ by simp [hs], fun i j hij ↦ ?_⟩
    have := hv (e i) (e j)
    rw [← g.apply_symm_apply (e i, v (e i)), ← g.apply_symm_apply (e j, v (e j)), hR] at this
    simp only [rel, hs, this, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    simp [hij.ne, this]
  · intro x hx
    obtain ⟨h2, h3⟩ := (mem_filter.mp hx).2
    have hr (i : Fin 8) : (x i).1 = i := Fin.ext (by simpa using h2 i)
    have hx' (h : Fin 8) : (h, (g (x (e.symm h))).2) = g (x (e.symm h)) := by
      refine Prod.ext ?_ rfl
      have h4 : (g (x (e.symm h))).1 = e (x (e.symm h)).1 := he _ (x (e.symm h)).2
      rw [hr, e.apply_symm_apply] at h4
      exact h4.symm
    refine mem_filter.mpr ⟨mem_univ _, fun i j ↦ ?_⟩
    rw [hx', hx']
    have key (i j : Fin 8) (hij : i < j) : ¬ S.edge (g (x i)) (g (x j)) := by
      rw [hR]
      have := h3 i j hij
      simp [rel] at this
      simp [this]
    rcases lt_trichotomy (e.symm i) (e.symm j) with h | h | h
    · exact key _ _ h
    · rw [h]; exact fun e ↦ S.cross e rfl
    · exact fun e ↦ key _ _ h (S.symm e)
  · intro v _
    funext h
    simp
  · intro x hx
    obtain ⟨h2, -⟩ := (mem_filter.mp hx).2
    have hr (i : Fin 8) : (x i).1 = i := Fin.ext (by simpa using h2 i)
    funext i
    apply g.injective
    simp only [g.apply_symm_apply, e.symm_apply_apply]
    refine Prod.ext ?_ rfl
    change e i = _
    conv_lhs => rw [← hr i]
    exact (he _ (x i).2).symm

end
end Marks.Identity

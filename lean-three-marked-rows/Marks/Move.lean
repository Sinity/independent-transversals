import Marks.Defs

/-!
# Moving a position to an unused row

`N R ρ` counts the choices of halves for `k` positions in the places `ρ i` without a conflict, where
`R a b` means that the first half of place `a` is in conflict with the second half of place `b`.
-/

open Finset

namespace Marks

variable {n k : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]

/-- No conflict. -/
def Good (ρ : Fin k → Fin n) (h : Fin k → Bool) : Prop :=
  ∀ i j, R (ρ i) (ρ j) → ¬ (h i = true ∧ h j = false)

instance (ρ : Fin k → Fin n) (h : Fin k → Bool) : Decidable (Good R ρ h) := by
  unfold Good; infer_instance

def N (ρ : Fin k → Fin n) : ℕ := #(univ.filter (Good R ρ))

variable (K : Finset (Fin k)) (ρ : Fin k → Fin n)

/-- No conflict outside `K`. -/
def Base (z : Fin k → Bool) : Prop :=
  ∀ i ∉ K, ∀ j ∉ K, R (ρ i) (ρ j) → ¬ (z i = true ∧ z j = false)

/-- The halves at place `a` without a conflict with the positions outside `K`. -/
def Allowed (z : Fin k → Bool) (a : Fin n) : Finset Bool := univ.filter fun v ↦
  ∀ j ∉ K, (R a (ρ j) → ¬ (v = true ∧ z j = false)) ∧ (R (ρ j) a → ¬ (z j = true ∧ v = false))

instance (z : Fin k → Bool) : Decidable (Base R K ρ z) := by
  unfold Base; infer_instance

/-- The choices with prescribed halves outside `K` and prescribed sets in `K`. -/
lemma card_fibre (B : (Fin k → Bool) → Fin k → Finset Bool)
    (hB : ∀ z z', (∀ i ∉ K, z i = z' i) → B z = B z') :
    #(univ.filter fun h : Fin k → Bool ↦ Base R K ρ h ∧ ∀ i ∈ K, h i ∈ B h i) =
      ∑ z ∈ univ.filter (fun z : Fin k → Bool ↦ (∀ i ∈ K, z i = false) ∧ Base R K ρ z),
        ∏ i ∈ K, #(B z i) := by
  classical
  let nf : (Fin k → Bool) → Fin k → Bool := fun h i ↦ if i ∈ K then false else h i
  have hnf (h : Fin k → Bool) : ∀ i ∉ K, nf h i = h i := fun i hi ↦ ite_eq_right hi
  have hbase (z z' : Fin k → Bool) (e : ∀ i ∉ K, z i = z' i) : Base R K ρ z ↔ Base R K ρ z' := by
    unfold Base
    refine forall₂_congr fun i hi ↦ forall₂_congr fun j hj ↦ ?_
    rw [e i hi, e j hj]
  rw [card_eq_sum_card_fiberwise (f := nf)
    (t := univ.filter (fun z : Fin k → Bool ↦ (∀ i ∈ K, z i = false) ∧ Base R K ρ z)) ?_]
  · refine sum_congr rfl fun z hz ↦ ?_
    obtain ⟨hz0, hz⟩ := (mem_filter.mp hz).2
    rw [show ∏ i ∈ K, #(B z i) = ∏ i, #(if i ∈ K then B z i else {z i}) by
      rw [← prod_subset (subset_univ K) fun i _ hi ↦ by rw [ite_eq_right hi, card_singleton]]
      exact prod_congr rfl fun i hi ↦ by rw [ite_eq_left hi]]
    rw [← Fintype.card_piFinset]
    congr 1
    ext h
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ i
      subst h3
      split_ifs with hi
      · rw [hB _ _ (hnf h)]
        exact h2 i hi
      · rw [mem_singleton, hnf h i hi]
    · intro h1
      have e : ∀ i ∉ K, h i = z i := fun i hi ↦ by simpa [hi] using h1 i
      refine ⟨⟨(hbase h z e).mpr hz, fun i hi ↦ ?_⟩, ?_⟩
      · rw [hB _ _ e]
        simpa [hi] using h1 i
      · funext i
        by_cases hi : i ∈ K
        · simp [nf, hi, hz0 i hi]
        · rw [hnf h i hi, e i hi]
  · intro h hh
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hh ⊢
    exact ⟨fun i hi ↦ ite_eq_left hi, (hbase _ _ (hnf h)).mpr hh.1⟩

lemma allowed_congr (z z' : Fin k → Bool) (e : ∀ i ∉ K, z i = z' i) (a : Fin n) :
    Allowed R K ρ z a = Allowed R K ρ z' a := by
  unfold Allowed
  refine filter_congr fun v _ ↦ forall₂_congr fun j hj ↦ ?_
  rw [e j hj]

lemma allowed_place (ρ' : Fin k → Fin n) (e : ∀ i ∉ K, ρ i = ρ' i) :
    Allowed R K ρ = Allowed R K ρ' ∧ Base R K ρ = Base R K ρ' := by
  constructor
  · funext z a
    unfold Allowed
    refine filter_congr fun v _ ↦ forall₂_congr fun j hj ↦ ?_
    rw [e j hj]
  · funext z
    unfold Base
    refine propext (forall₂_congr fun i hi ↦ forall₂_congr fun j hj ↦ ?_)
    rw [e i hi, e j hj]

/-- All positions of `K` in one place. -/
lemma N_same (hR : ∀ a, ¬ R a a) (a : Fin n) (ha : ∀ i ∈ K, ρ i = a) : N R ρ =
    ∑ z ∈ univ.filter (fun z : Fin k → Bool ↦ (∀ i ∈ K, z i = false) ∧ Base R K ρ z),
      #(Allowed R K ρ z a) ^ #K := by
  simp_rw [← prod_const]
  rw [← card_fibre R K ρ (fun z _ ↦ Allowed R K ρ z a) fun z z' e ↦ by
    funext; exact allowed_congr R K ρ z z' e a, N]
  congr 1
  refine filter_congr fun h _ ↦ ?_
  constructor
  · intro hg
    refine ⟨fun i _ j _ ↦ hg i j, fun i hi ↦ ?_⟩
    rw [Allowed, mem_filter, and_iff_right (mem_univ _)]
    exact fun j _ ↦ ⟨fun r ↦ hg i j (by rwa [ha i hi]), fun r ↦ hg j i (by rwa [ha i hi])⟩
  · rintro ⟨h1, h2⟩ i j r
    by_cases hi : i ∈ K <;> by_cases hj : j ∈ K
    · rw [ha i hi, ha j hj] at r
      exact absurd r (hR a)
    · exact ((mem_filter.mp (h2 i hi)).2 j hj).1 (by rwa [← ha i hi])
    · exact ((mem_filter.mp (h2 j hj)).2 i hi).2 (by rwa [← ha j hj])
    · exact h1 i hi j hj r

/-- One position of `K` in another place. -/
lemma N_moved (a b : Fin n) {p : Fin k} (hp : p ∈ K) (ha : ∀ i ∈ K, i ≠ p → ρ i = a)
    (hb : ρ p = b) : N R ρ ≤
    ∑ z ∈ univ.filter (fun z : Fin k → Bool ↦ (∀ i ∈ K, z i = false) ∧ Base R K ρ z),
      #(Allowed R K ρ z b) * #(Allowed R K ρ z a) ^ (#K - 1) := by
  have e (z : Fin k → Bool) : #(Allowed R K ρ z b) * #(Allowed R K ρ z a) ^ (#K - 1) =
      ∏ i ∈ K, #(if i = p then Allowed R K ρ z b else Allowed R K ρ z a) := by
    rw [← mul_prod_erase K _ hp, ite_eq_left rfl, ← card_erase_of_mem hp, ← prod_const]
    congr 1
    exact prod_congr rfl fun i hi ↦ by rw [ite_eq_right (ne_of_mem_erase hi)]
  simp_rw [e]
  rw [← card_fibre R K ρ (fun z i ↦ if i = p then Allowed R K ρ z b else Allowed R K ρ z a)
    fun z z' e ↦ by funext i; rw [allowed_congr R K ρ z z' e, allowed_congr R K ρ z z' e], N]
  refine card_le_card fun h hh ↦ ?_
  have hg : Good R ρ h := (mem_filter.mp hh).2
  refine mem_filter.mpr ⟨mem_univ h, fun i _ j _ ↦ hg i j, fun i hi ↦ ?_⟩
  split_ifs with hip
  · subst hip
    rw [Allowed, mem_filter, and_iff_right (mem_univ _)]
    exact fun j _ ↦ ⟨fun r ↦ hg i j (by rwa [hb]), fun r ↦ hg j i (by rwa [hb])⟩
  · rw [Allowed, mem_filter, and_iff_right (mem_univ _)]
    exact fun j _ ↦ ⟨fun r ↦ hg i j (by rwa [ha i hi hip]), fun r ↦ hg j i (by rwa [ha i hi hip])⟩

lemma pow_swap (x y m : ℕ) : y * x ^ m + x * y ^ m ≤ x ^ (m + 1) + y ^ (m + 1) := by
  rcases le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := Nat.mul_le_mul_left d (Nat.pow_le_pow_left h m)
    rw [pow_succ, pow_succ]
    nlinarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := Nat.mul_le_mul_left d (Nat.pow_le_pow_left h m)
    rw [pow_succ, pow_succ]
    nlinarith

/-- **Moving one position.** The positions `K` form row `a`, and `b` is not used. -/
theorem N_move (hR : ∀ a, ¬ R a a) (r : Fin k → Fin n) (σ : Equiv.Perm (Fin n)) (p : Fin k)
    (b : Fin n) (hb : ∀ i, r i ≠ b) :
    N R (σ ∘ Function.update r p b) + N R (σ ∘ Equiv.swap (r p) b ∘ Function.update r p b) ≤
      N R (σ ∘ r) + N R (σ ∘ Equiv.swap (r p) b ∘ r) := by
  classical
  set a := r p with ha
  set K : Finset (Fin k) := univ.filter (r · = a) with hK
  have hpK : p ∈ K := by simp [hK, ha]
  have hKp : 1 ≤ #K := card_pos.mpr ⟨p, hpK⟩
  have mem (i) (hi : i ∈ K) : r i = a := by simpa [hK] using hi
  have out (i) (hi : i ∉ K) : r i ≠ a := by simpa [hK] using hi
  have ne (i) (hi : i ∉ K) : i ≠ p := fun e ↦ hi (e ▸ hpK)
  have s1 := N_same R K (σ ∘ r) hR (σ a) fun i hi ↦ by simp [mem i hi]
  have s2 := N_same R K (σ ∘ Equiv.swap a b ∘ r) hR (σ b) fun i hi ↦ by simp [mem i hi]
  have m1 := N_moved R K (σ ∘ Function.update r p b) (σ a) (σ b) hpK
    (fun i hi hip ↦ by simp [hip, mem i hi]) (by simp)
  have m2 := N_moved R K (σ ∘ Equiv.swap a b ∘ Function.update r p b) (σ b) (σ a) hpK
    (fun i hi hip ↦ by simp [hip, mem i hi]) (by simp)
  obtain ⟨e1, e1'⟩ := allowed_place R K (σ ∘ Equiv.swap a b ∘ r) (σ ∘ r) fun i hi ↦ by
    simp [Equiv.swap_apply_of_ne_of_ne (out i hi) (hb i)]
  obtain ⟨e2, e2'⟩ := allowed_place R K (σ ∘ Function.update r p b) (σ ∘ r) fun i hi ↦ by
    simp [ne i hi]
  obtain ⟨e3, e3'⟩ := allowed_place R K (σ ∘ Equiv.swap a b ∘ Function.update r p b) (σ ∘ r)
    fun i hi ↦ by simp [ne i hi, Equiv.swap_apply_of_ne_of_ne (out i hi) (hb i)]
  simp only [e1, e1', e2, e2', e3, e3'] at s1 s2 m1 m2
  rw [s1, s2, ← sum_add_distrib]
  refine (add_le_add m1 m2).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ ↦ ?_
  have := pow_swap #(Allowed R K (σ ∘ r) z (σ a)) #(Allowed R K (σ ∘ r) z (σ b)) (#K - 1)
  rwa [Nat.sub_add_cancel hKp] at this

end Marks

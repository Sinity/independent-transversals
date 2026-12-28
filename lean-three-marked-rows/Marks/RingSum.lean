import Marks.Collapse
import Ring.Sharp

/-! # A ring among the places -/

open Finset

namespace Marks

variable {n : ℕ} (L : ℕ)

/-- The next place in the ring of the places `0, …, L - 1`. -/
def Next (a b : Fin n) : Prop := a.val < L ∧ b.val = (a.val + 1) % L

instance : DecidableRel (Next L (n := n)) := fun _ _ ↦ by unfold Next; infer_instance

/-- The places outside the ring. -/
def Free (a : Fin n) : Prop := L ≤ a.val

instance : DecidablePred (Free L (n := n)) := fun _ ↦ by unfold Free; infer_instance

variable {L}

lemma next_irrefl (hL : 2 ≤ L) (a : Fin n) : ¬ Next L a a := by
  rintro ⟨h1, h2⟩
  rcases (show a.val + 1 ≤ L by omega).eq_or_lt with h | h
  · rw [h, Nat.mod_self] at h2; omega
  · rw [Nat.mod_eq_of_lt h] at h2; omega

lemma free_next (hL : 2 ≤ L) (a : Fin n) (ha : Free L a) (b : Fin n) :
    ¬ Next L a b ∧ ¬ Next L b a := by
  unfold Free at ha
  refine ⟨fun h ↦ absurd h.1 (by omega), fun h ↦ ?_⟩
  have := Nat.mod_lt (b.val + 1) (show 0 < L by omega)
  rw [← h.2] at this
  omega

variable [NeZero L] (hL : 2 ≤ L) (hLn : L ≤ n)

/-- The place of a row of the ring. -/
abbrev em (hLn : L ≤ n) : Fin L ↪ Fin n := Fin.castLEEmb hLn

include hL in
lemma next_em (a b : Fin L) : Next L (em hLn a) (em hLn b) ↔ b = a + 1 := by
  rw [Fin.ext_iff, Ring.val_succ hL, Next]
  have := a.isLt
  simp only [em, Fin.coe_castLEEmb, Fin.val_castLE, this, true_and]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- The label of a row and a half. -/
def lab (hLn : L ≤ n) (g : Fin n → Bool) : Fin L ↪ Fin L × Bool × Fin 1 :=
  ⟨fun i ↦ (i, g (em hLn i), 0), fun _ _ h ↦ congrArg Prod.fst h⟩

include hL in
lemma lab_ok (Y : Finset (Fin L)) (g : Fin n → Bool) :
    ((Y.map (lab hLn g) : Finset _) : Set (Fin L × Bool × Fin 1)).Pairwise (Ring.split L 1 hL).ok ↔
      ∀ i ∈ Y.map (em hLn), ∀ j ∈ Y.map (em hLn), Next L i j → ¬ (g i = true ∧ g j = false) := by
  constructor
  · intro h i hi j hj hij hg
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hj
    have e := (next_em hL hLn a b).mp hij
    have ne : lab hLn g a ≠ lab hLn g b := fun h ↦ by
      have := (lab hLn g).injective h
      exact Ring.add_one_ne L hL a (e.symm.trans this.symm)
    have hok := h (mem_coe.mpr (mem_map_of_mem _ ha)) (mem_coe.mpr (mem_map_of_mem _ hb)) ne
    exact hok.2 (.inl ⟨hg.1, hg.2, e⟩)
  · intro h x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp (mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := mem_map.mp (mem_coe.mp hy)
    refine ⟨fun e ↦ hxy (congrArg _ e), ?_⟩
    rintro (⟨h1, h2, e⟩ | ⟨h1, h2, e⟩)
    · exact h _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb) ((next_em hL hLn a b).mpr e) ⟨h1, h2⟩
    · exact h _ (mem_map_of_mem _ hb) _ (mem_map_of_mem _ ha) ((next_em hL hLn b a).mpr e) ⟨h1, h2⟩

lemma card_agree (Y : Finset (Fin n)) (v : Fin n → Bool) :
    #(univ.filter fun g : Fin n → Bool ↦ ∀ i ∈ Y, g i = v i) = 2 ^ (n - #Y) := by
  have : (univ.filter fun g : Fin n → Bool ↦ ∀ i ∈ Y, g i = v i) =
      Fintype.piFinset fun i ↦ if i ∈ Y then {v i} else univ := by
    ext g
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i ↦ ?_
    split_ifs with h <;> simp [h]
  rw [this, Fintype.card_piFinset, ← prod_mul_prod_compl Y,
    prod_congr rfl fun i hi ↦ show #(if i ∈ Y then {v i} else (univ : Finset Bool)) = 1 by simp [hi],
    prod_congr rfl fun i hi ↦ show #(if i ∈ Y then {v i} else (univ : Finset Bool)) = 2 by
      simp [mem_compl.mp hi]]
  rw [prod_const_one, prod_const, one_mul, card_compl, Fintype.card_fin]

include hL in
/-- The choices of halves without conflict, over all sets of `l` rows of the ring. -/
theorem ring_sum {l : ℕ} (hl : l ≤ L) :
    ((∑ Y ∈ powersetCard l (univ : Finset (Fin L)), G (Next L) (Y.map (em hLn)) : ℕ) : ℝ) =
      2 ^ (n - l) * ExactRows.System.ringValue L l := by
  classical
  have hc := Ring.count L 1 hL hl
  rw [Nat.cast_one, one_pow, one_mul] at hc
  rw [← hc]
  norm_cast
  let P : Finset (Σ _ : Finset (Fin L), Fin n → Bool) :=
    (powersetCard l univ).sigma fun Y ↦ univ.filter fun g ↦
      ∀ i ∈ Y.map (em hLn), ∀ j ∈ Y.map (em hLn), Next L i j → ¬ (g i = true ∧ g j = false)
  have hP : ∑ Y ∈ powersetCard l (univ : Finset (Fin L)), G (Next L) (Y.map (em hLn)) = #P := by
    rw [card_sigma]; rfl
  have mP (a) : a ∈ P ↔ #a.1 = l ∧
      ((a.1.map (lab hLn a.2) : Finset _) : Set _).Pairwise (Ring.split L 1 hL).ok := by
    simp only [P, mem_sigma, mem_powersetCard, subset_univ, true_and, mem_filter, mem_univ, lab_ok]
  have hm : ∀ a ∈ P, a.1.map (lab hLn a.2) ∈ (Ring.split L 1 hL).sets l := by
    intro a ha
    rw [ExactRows.System.memS, card_map]
    exact (mP a).mp ha
  rw [hP, card_eq_sum_card_fiberwise hm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hs1, hs2⟩ := (ExactRows.System.memS _).mp hs
  let Y := s.image Prod.fst
  have inj : Set.InjOn Prod.fst (s : Set (Fin L × Bool × Fin 1)) := by
    intro x hx y hy e
    by_contra hxy
    exact (hs2 hx hy hxy).1 e
  have hY : #Y = l := (card_image_of_injOn inj).trans hs1
  let v : Fin n → Bool := fun x ↦ decide (∃ i, em hLn i = x ∧ (i, true, 0) ∈ s)
  have hv (i : Fin L) (hi : i ∈ Y) : (i, v (em hLn i), 0) ∈ s := by
    obtain ⟨⟨i, b, c⟩, hx, rfl⟩ := mem_image.mp hi
    obtain rfl : c = 0 := Subsingleton.elim _ _
    cases b with
    | true =>
      have : v (em hLn i) = true := decide_eq_true ⟨i, rfl, hx⟩
      rwa [this]
    | false =>
      have : v (em hLn i) = false := decide_eq_false fun ⟨j, e, hj⟩ ↦ by
        obtain rfl := (em hLn).injective e
        have := inj hj hx rfl
        simp at this
      rwa [this]
  have key (g : Fin n → Bool) : Y.map (lab hLn g) = s ↔ ∀ x ∈ Y.map (em hLn), g x = v x := by
    constructor
    · intro h x hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      have h1 : (i, g (em hLn i), (0 : Fin 1)) ∈ s := by
        rw [← h]; exact mem_map_of_mem (lab hLn g) hi
      exact congrArg (fun x ↦ x.2.1) (inj h1 (hv i hi) rfl)
    · intro h
      refine eq_of_subset_of_card_le ?_ (by rw [card_map, hY, hs1])
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      have := hv i hi
      rwa [← h _ (mem_map_of_mem _ hi)] at this
  rw [← hY, ← card_map (em hLn), ← card_agree (Y.map (em hLn)) v]
  refine card_bij' (fun a _ ↦ a.2) (fun g _ ↦ ⟨Y, g⟩) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨-, h⟩ := mem_filter.mp ha
    have e : Y = a.1 := by
      ext i
      simp [Y, ← h, lab]
    exact mem_filter.mpr ⟨mem_univ _, (key a.2).mp (e ▸ h)⟩
  · intro g hg
    have h := (key g).mpr (mem_filter.mp hg).2
    refine mem_filter.mpr ⟨(mP _).mpr ⟨hY, ?_⟩, h⟩
    dsimp only
    rw [h]
    exact hs2
  · intro a ha
    obtain ⟨-, h⟩ := mem_filter.mp ha
    have e : Y = a.1 := by
      ext i
      simp [Y, ← h, lab]
    exact Sigma.ext e HEq.rfl
  · intro g _
    rfl

end Marks

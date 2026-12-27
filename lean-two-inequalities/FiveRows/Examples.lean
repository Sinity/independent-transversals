module
public import Equality
@[expose] public section
noncomputable section
namespace Five
open Finset Function TwoInequalities
open FreeLabel hiding count
set_option linter.unusedSectionVars false
open scoped Classical
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
    {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {S : Finset R}


namespace Examples

abbrev Row := Fin 5
abbrev Lab (_ : Row) := Bool
abbrev Mate := Row → Bool → Row
def next (f : Mate) (x : V Lab) : V Lab := ⟨f x.1 x.2, !x.2⟩
def graphOf (f : Mate) : SimpleGraph (V Lab) where
  Adj u v := next f u = v ∧ next f v = u ∧ v.1 ≠ u.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2 rfl⟩

def unitMass (_ : V Lab) : ℝ := 1
theorem system (f : Mate) : IsSystem (graphOf f) unitMass := by
  refine ⟨fun x ↦ zero_le_one,fun i ↦ ?_,fun u ↦ ?_⟩
  · norm_num [Lab,unitMass,Fintype.sum_bool]
  · rw [← sum_conflict, sum_eq_single_of_mem (next f u) (mem_univ _)]
    · unfold conflict; split <;> norm_num [unitMass]
    · intro v _ hv
      rw [conflict,ite_eq_right (fun h ↦ hv h.2.1.symm),zero_mul]

theorem one (f : Mate) : OnePartnerRow (support (graphOf f) unitMass) :=
  fun _ _ _ h k _ _ ↦ congrArg Sigma.fst (h.1.1.symm.trans k.1.1)

def hit (i j k : Row) : ℝ := if i ≠ j ∧ k = j then 1 else 0
lemma evalLink {f : Mate} (hf : ∀ i b, f (f i b) (!b) = i) (i j : Row) :
    linkMass (graphOf f) unitMass i j = hit i j (f i true) + hit i j (f i false) := by
  have hh (a : Bool) : (∑ b : Lab j with i ≠ j ∧ (graphOf f).Adj ⟨i,a⟩ ⟨j,b⟩,
      unitMass ⟨i,a⟩ * unitMass ⟨j,b⟩) = hit i j (f i a) := by
    rw [sum_filter,sum_eq_single_of_mem (!a) (mem_univ _)]
    · by_cases h : i ≠ j ∧ f i a = j
      · obtain ⟨h,rfl⟩ := h
        have hg : (graphOf f).Adj ⟨i,a⟩ ⟨f i a,!a⟩ := by
          refine ⟨rfl,?_,h.symm⟩
          simp [next,hf]
        simp [h,hg,unitMass,hit]
      · have hn : ¬(i ≠ j ∧ (graphOf f).Adj ⟨i,a⟩ ⟨j,!a⟩) :=
          fun g ↦ h ⟨g.1,congrArg Sigma.fst g.2.1⟩
        simp [hit,h,hn]
    · intro b _ hb
      exact ite_eq_right (fun g ↦ hb (congrArg (fun z : V Lab ↦ z.2) g.2.1.symm))
  rw [linkMass]; change (∑ a : Bool, _) = _
  rw [Fintype.sum_bool]
  simp only [sum_filter] at hh ⊢
  refine Eq.trans ?_ (congrArg₂ (· + ·) (hh true) (hh false))
  congr 1 <;> refine sum_congr rfl fun b _ ↦ ?_ <;> split_ifs <;> rfl

lemma evalRow {f : Mate} (hf : ∀ i b, f (f i b) (!b) = i) (i : Row) :
    d (linkMass (graphOf f) unitMass) univ i =
      (if i ≠ f i true then 1 else 0) + (if i ≠ f i false then 1 else 0) := by
  have hs (k : Row) : ∑ j, hit i j k = if i ≠ k then 1 else 0 := by
    rw [sum_eq_single_of_mem k (mem_univ _) (fun j _ hj ↦ by simp [hit,Ne.symm hj])]
    simp [hit]
  simp only [d,evalLink hf,sum_add_distrib,hs]

lemma cap {f : Mate} (hf : ∀ i b, f (f i b) (!b) = i)
    (hd : ∀ i, f i true = f i false → f i true = i) (i j : Row) :
    linkMass (graphOf f) unitMass i j ≤ 1 := by
  rw [evalLink hf]; unfold hit
  split_ifs with a b b <;> norm_num
  exact False.elim (a.1 ((hd i (a.2.trans b.2.symm)).symm.trans a.2))

/-- The first four rows form a ring. Row 4 has no neighbours. -/
def fourRing (i : Row) (b : Bool) : Row :=
  if i = 4 then 4 else if b then if i = 3 then 0 else i+1 else if i = 0 then 3 else i-1

theorem boundary :
    IsSystem (graphOf fourRing) unitMass ∧ Z (graphOf fourRing) unitMass 4 = 2 ∧
    (∀ i, i ≠ 4 → Z (graphOf fourRing) unitMass i = 8) ∧ H (graphOf fourRing) unitMass = 1 := by
  have hf : ∀ i b, fourRing (fourRing i b) (!b) = i := by decide
  have hd : ∀ i, fourRing i true = fourRing i false → fourRing i true = i := by decide
  have he : ∀ i, i ≠ 4 → i ≠ fourRing i true ∧ i ≠ fourRing i false := by decide
  have hi : d (linkMass (graphOf fourRing) unitMass) univ 4 = 0 := by
    rw [evalRow hf]; norm_num [fourRing]
  have hj : ∀ j, j ≠ 4 → d (linkMass (graphOf fourRing) unitMass) univ j = 2 := by
    intro j h; rw [evalRow hf]; norm_num [(he j h).1,(he j h).2]
  have h : Extremal (graphOf fourRing) unitMass := ⟨one _,Or.inr ⟨4,hi,hj,cap hf hd⟩⟩
  have hc := (equality (system _) (by decide)).mpr h
  have hl := cap hf hd
  rw [linkMass_eq] at hi hj hl
  obtain ⟨a,b⟩ := isolatedCounts (system _) (by decide) (one _) hi hj
  exact ⟨system _,a.mpr hl,b hl,hc⟩
#print axioms boundary
end Examples
end Five

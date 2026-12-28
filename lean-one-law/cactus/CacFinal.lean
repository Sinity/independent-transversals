import CacFin
import CacMain

/-!
# The cactus theorem at degree two: final statements
-/

namespace Cactus
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I]

/-- **Theorem 6.1, part 1 of the paper.** Every system of degree at most two whose row
graph is a cactus has a strong law. -/
theorem cactus_strong (G : SimpleGraph (I × Fin (2 * 2))) (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b))
    (deg : ∀ v, (G.neighborSet v).ncard ≤ 2) (cactus : IsCactus (Thick.rowsOf G)) :
    ∃ P, Strong G P := by
  have S := sys_of rows deg
  rw [strong_iff]
  rcases isEmpty_or_nonempty I with hI | ⟨⟨c⟩⟩
  · refine ⟨fun _ => 1, fun _ => zero_le_one, by simp, fun _ _ i => isEmptyElim i, fun k _ ne => ?_⟩
    obtain ⟨j, _⟩ := ne
    exact isEmptyElim j
  · have R := cactus_rooted all_cycles links S _ univ rfl c (mem_univ c) (by rw [rowsOf_eq]; exact cactus)
    refine SL.union S (B := univ) (C := {c}) (by simp) (by simp) (fun i hi hic => ?_) ?_ R
    · exact absurd (mem_singleton.1 hi) hic
    · have E : En (Sum.elim (Empty.elim : Empty → I) fun _ : Unit => c) ({c} : Finset I) := by
        refine ⟨?_, ?_, fun i hi => ⟨.inr (), (mem_singleton.1 hi).symm⟩⟩
        · rintro (i | i) (j | j) _; exacts [i.elim, i.elim, j.elim, rfl]
        · rintro (i | i); exacts [i.elim, mem_singleton_self c]
      exact (SL.one G rows c).move E (en_sub _)

/-- **Theorem 1.1.C of the paper.** Every system of degree at most two whose row graph is a cactus has a
good law. -/
theorem cactus_good (G : SimpleGraph (I × Fin (2 * 2))) (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b))
    (deg : ∀ v, (G.neighborSet v).ncard ≤ 2) (cactus : IsCactus (Thick.rowsOf G)) :
    ∃ P, Thick.Good G P :=
  (cactus_strong G rows deg cactus).imp fun _ => Strong.good

/-- **Theorem 6.1, part 2.** The rows are covered by `B` and `C`, which share exactly the
row `c`, and there are no conflicts between other rows of `B` and of `C`. If the row graph of `B` is
a cactus and `C` has a strong law, then the whole system has a strong law. -/
theorem attach_cactus (G : SimpleGraph (I × Fin (2 * 2))) (rows : ∀ i a b, ¬ G.Adj (i, a) (i, b))
    (deg : ∀ v, (G.neighborSet v).ncard ≤ 2) (B C : Finset I) (c : I) (cover : B ∪ C = univ)
    (share : B ∩ C = {c}) (sep : ∀ i ∈ B, i ≠ c → ∀ j ∈ C, j ≠ c → ∀ a b, ¬ G.Adj (i, a) (j, b))
    (cactus : IsCactus (Thick.rowsOf (sub G B))) (strong : ∃ P, Strong (sub G C) P) :
    ∃ P, Strong G P := by
  rw [strong_iff] at strong ⊢
  have cB : c ∈ B := (mem_inter.1 (share ▸ mem_singleton_self c)).1
  have h : SL (G : SimpleGraph (I × L)) (fun j : C => j.1) C := by
    have := strong.of_sub
    convert this
  exact SL.union (sys_of rows deg) cover share
    (fun i hi hic j hj hjc a b hab => sep j hj hjc i hi hic b a hab.symm)
    h (RL.of_cactus all_cycles links rows deg cB cactus)

end
end Cactus

#print axioms Cactus.cactus_strong
#print axioms Cactus.cactus_good
#print axioms Cactus.attach_cactus

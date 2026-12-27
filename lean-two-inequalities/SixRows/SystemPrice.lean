import Price
import Wedge

noncomputable section
namespace Price
open Finset Five TwoInequalities Wedge
open scoped Classical
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (V L)} {m : V L → ℝ} {S J : Finset R}

theorem systemCaps (sys : IsSystem G m) (S : Finset R) : Caps S (link G m) :=
  ⟨fun i _ j _ ↦ link_nonneg sys.nonneg i j, fun i _ j _ ↦ link_symm i j,
    fun i _ ↦ d2 sys S i⟩

theorem systemMoments (sys : IsSystem G m) : Moments (moment G m) := by
  refine ⟨fun i _ h ↦ half sys i h, ?_⟩
  intro i F hf
  constructor
  · exact sum_nonneg fun _ _ ↦ mul_nonneg (sys.nonneg _) (prod_nonneg fun _ _ ↦ r0 sys _ _)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < F.card by rw [hf]; decide)
  refine le_trans ?_ (half sys i (A := F.erase a) (by rw [card_erase_of_mem ha,hf]))
  unfold moment
  apply Imono sys
  intro z
  rw [← mul_prod_erase _ _ ha]
  apply mul_le_of_le_one_left (prod_nonneg fun _ _ ↦ r0 sys _ _)
  simpa only [deg, sum_singleton] using deg1 sys {a} ⟨i,z⟩

theorem systemAggregate (sys : IsSystem G m) (hs : S.card = 6)
    (hk : J.card = 4 ∨ J.card = 5) :
    (if J.card = 5 then 1 else 0 : ℝ) *
      pairs S (fun a b ↦ link G m a b * tau (link G m a b)) ≤
    pairs S (fun a b ↦ ((J.card : ℝ) - 2 * u J a b) * (link G m a b * tau (link G m a b))) +
      2/3 * pairs S (fun a b ↦ net J (link G m) (moment G m) a b ((S.erase a).erase b)) :=
  aggregate (systemCaps sys S) (systemMoments sys) hs hk

#print axioms systemAggregate
end Price

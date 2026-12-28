import FourRows.Arith

/-! One link. An edge endpoint is marked when its degree within the link is one. -/

namespace FourRows

open Finset

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- A link has `n` edges, `D` of them doubly marked and `U` without a mark. Deleting any `T ≤ D`
doubly marked edges leaves at least `f (n - T)` edges with a mark. -/
theorem link (R : α → β → Prop) [∀ a b, Decidable (R a b)] (P : α → Prop) (Q : β → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hP : ∀ a b, R a b → ¬ P a → ∃ b' ≠ b, R a b')
    (hQ : ∀ a b, R a b → ¬ Q b → ∃ a' ≠ a, R a' b)
    (T : ℕ) (hT : T ≤ #{p : α × β | R p.1 p.2 ∧ P p.1 ∧ Q p.2}) :
    T + #{p : α × β | R p.1 p.2 ∧ ¬ P p.1 ∧ ¬ Q p.2} + f (#{p : α × β | R p.1 p.2} - T)
      ≤ #{p : α × β | R p.1 p.2} := by
  set E : Finset (α × β) := {p | R p.1 p.2}
  set D : Finset (α × β) := {p | R p.1 p.2 ∧ P p.1 ∧ Q p.2}
  set U : Finset (α × β) := {p | R p.1 p.2 ∧ ¬ P p.1 ∧ ¬ Q p.2}
  have hDE : D ⊆ E := fun p hp => by simp only [D, E, mem_filter] at *; tauto
  have hUS : U ⊆ E \ D := fun p hp => by simp only [U, D, E, mem_sdiff, mem_filter] at *; tauto
  have cS : #(E \ D) + #D = #E := card_sdiff_add_card_eq_card hDE
  have cU := card_le_card hUS
  have mS : ∀ a b, R a b → ¬ P a ∨ ¬ Q b → (a, b) ∈ E \ D := fun a b h1 h2 => by
    simp only [D, E, mem_sdiff, mem_filter, mem_univ, true_and]; tauto
  have one : 1 ≤ #U → 3 ≤ #(E \ D) := by
    intro h
    obtain ⟨⟨a, b⟩, hab⟩ := card_pos.mp h
    simp only [U, mem_filter, mem_univ, true_and] at hab
    obtain ⟨b', hb', h1⟩ := hP a b hab.1 hab.2.1
    obtain ⟨a', ha', h2⟩ := hQ a b hab.1 hab.2.2
    have : ({(a, b), (a, b'), (a', b)} : Finset (α × β)) ⊆ E \ D := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> apply mS <;> tauto
    refine le_trans (le_of_eq ?_) (card_le_card this)
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp [hb'.symm, ha'.symm]
  have two : 2 ≤ #U → 4 ≤ #(E \ D) := by
    intro h
    obtain ⟨⟨a, b⟩, h1, ⟨a₂, b₂⟩, h2, hne⟩ := one_lt_card.mp h
    simp only [U, mem_filter, mem_univ, true_and] at h1 h2
    by_cases haa : a = a₂
    · subst haa
      have hbb : b ≠ b₂ := fun h => hne (by rw [h])
      obtain ⟨c, hc, h3⟩ := hQ a b h1.1 h1.2.2
      obtain ⟨c₂, hc₂, h4⟩ := hQ a b₂ h2.1 h2.2.2
      have : ({(a, b), (c, b), (a, b₂), (c₂, b₂)} : Finset (α × β)) ⊆ E \ D := by
        intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> apply mS <;> tauto
      refine le_trans (le_of_eq ?_) (card_le_card this)
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
        simp [hc.symm, hc₂.symm, hbb]
    · obtain ⟨c, hc, h3⟩ := hP a b h1.1 h1.2.1
      obtain ⟨c₂, hc₂, h4⟩ := hP a₂ b₂ h2.1 h2.2.1
      have : ({(a, b), (a, c), (a₂, b₂), (a₂, c₂)} : Finset (α × β)) ⊆ E \ D := by
        intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> apply mS <;> tauto
      refine le_trans (le_of_eq ?_) (card_le_card this)
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
        simp [hc.symm, hc₂.symm, haa]
  generalize hn : #E - T = n
  match n with
  | 0 => simp only [f]; omega
  | 1 => simp only [f]; omega
  | 2 => simp only [f]; omega
  | 3 => simp only [f]; omega
  | n + 4 => simp only [f]; omega

end FourRows

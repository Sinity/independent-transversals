module

public import DenseLinks.Merge
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Merging along dense links, then along a forest

The rows are labelled by the vertices of a forest `T`. Rows with the same label are joined by
chains of dense links, and linked rows with different labels are adjacent in `T`. We merge rows
until no link is left. Dense links are merged first, because they survive the merging of other
rows. Then the links form a forest of rows, and a row linked to only one other row can be merged
into it.
-/

public section

namespace DenseLinks

open Finset

/-- A finite nonempty acyclic graph has a vertex with at most one neighbour. -/
theorem exists_forall_adj_eq {W : Type*} [Finite W] [Nonempty W] {H : SimpleGraph W}
    (hH : H.IsAcyclic) : ∃ w, ∀ a b, H.Adj w a → H.Adj w b → a = b := by
  classical
  have := Fintype.ofFinite W
  by_contra! hcon
  have hdeg : ∀ w, 2 ≤ H.degree w := by
    intro w
    obtain ⟨a, b, ha, hb, hab⟩ := hcon w
    rw [← H.card_neighborFinset_eq_degree]
    exact one_lt_card.mpr ⟨a, by simpa using ha, b, by simpa using hb, hab⟩
  have h1 := H.sum_degrees_eq_twice_card_edges
  have h2 : ∑ _w : W, 2 ≤ ∑ w, H.degree w := sum_le_sum fun w _ ↦ hdeg w
  have h3 := hH.ncard_edgeSet_add_one_le_card
  rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card] at h3
  rw [sum_const, card_univ, smul_eq_mul] at h2
  change #H.edgeFinset + 1 ≤ _ at h3
  lia

namespace MeasuredGraph

section Merge

variable {R V : Type*} [Fintype R] [Fintype V] [DecidableEq R] {G : MeasuredGraph R V}
  {M Q : R} {f : V → V → ℝ} (hf : G.IsCoupling M Q f) (hMQ : M ≠ Q)
include hf hMQ

theorem Linked.of_merge {r s : R} (h : (G.merge M Q f hf hMQ).Linked r s) :
    r ≠ M ∧ s ≠ M ∧ (G.Linked r s ∨ (r = Q ∧ G.Linked M s) ∨ (s = Q ∧ G.Linked M r)) := by
  obtain ⟨a, b, ha, hb, -, hr, hs, h⟩ := h
  obtain ⟨ha1, ha2, -⟩ := mass_pos_of_mergeMass_pos ha
  obtain ⟨hb1, hb2, -⟩ := mass_pos_of_mergeMass_pos hb
  refine ⟨hr, hs, ?_⟩
  rcases h with h | ⟨hQ, h⟩ | ⟨hQ, h⟩
  exacts [.inl ⟨_, _, ha2, hb2, h⟩, .inr (.inl ⟨hQ, _, _, ha1, hb2, h⟩),
    .inr (.inr ⟨hQ, _, _, hb1, ha2, h⟩)]

theorem nbrMass_le_merge {r s : R} (hr : r ≠ M) (hs : s ≠ M) (hrs : r ≠ s) (a : V × V) :
    G.nbrMass r a.2 s ≤ (G.merge M Q f hf hMQ).nbrMass r a s := by
  classical
  rw [nbrMass, ← sum_mergeMass_snd hf s fun w ↦ if G.adj r a.2 s w then (1 : ℝ) else 0]
  refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (mergeMass_nonneg hf s b)
  by_cases h : G.adj r a.2 s b.2
  · rw [ite_eq_left h, ite_eq_left (show (G.merge M Q f hf hMQ).adj r a s b from
      ⟨hrs, hr, hs, .inl h⟩)]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

theorem nbrMass_fst_le_merge {s : R} (hs : s ≠ M) (hsQ : s ≠ Q) (a : V × V) :
    G.nbrMass M a.1 s ≤ (G.merge M Q f hf hMQ).nbrMass Q a s := by
  classical
  rw [nbrMass, ← sum_mergeMass_snd hf s fun w ↦ if G.adj M a.1 s w then (1 : ℝ) else 0]
  refine sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (mergeMass_nonneg hf s b)
  by_cases h : G.adj M a.1 s b.2
  · rw [ite_eq_left h, ite_eq_left (show (G.merge M Q f hf hMQ).adj Q a s b from
      ⟨hsQ.symm, hMQ.symm, hs, .inr (.inl ⟨rfl, h⟩)⟩)]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

theorem nbrMass_snd_le_merge {s : R} (hs : s ≠ M) (hsQ : s ≠ Q) (b : V × V) :
    G.nbrMass s b.2 M ≤ (G.merge M Q f hf hMQ).nbrMass s b Q := by
  classical
  rw [nbrMass, ← sum_mergeMass_fst hf fun w ↦ if G.adj s b.2 M w then (1 : ℝ) else 0]
  refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (mergeMass_nonneg hf Q a)
  by_cases h : G.adj s b.2 M a.1
  · rw [ite_eq_left h, ite_eq_left (show (G.merge M Q f hf hMQ).adj s b Q a from
      ⟨hsQ, hs, hMQ.symm, .inr (.inr ⟨rfl, G.symm h⟩)⟩)]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

/-- A dense link between two other rows survives the merging. -/
theorem Dense.merge {r s : R} (hr : r ≠ M) (hs : s ≠ M) (hrs : r ≠ s) (h : G.Dense r s) :
    (G.merge M Q f hf hMQ).Dense r s := by
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  exact ⟨x, y, hxy,
    fun a ha ↦ (hx _ (mass_pos_of_mergeMass_pos ha).2.1).trans
      (nbrMass_le_merge hf hMQ hr hs hrs a),
    fun b hb ↦ (hy _ (mass_pos_of_mergeMass_pos hb).2.1).trans
      (nbrMass_le_merge hf hMQ hs hr hrs.symm b)⟩

/-- A dense link of the row `M` becomes a dense link of the row `Q`. -/
theorem Dense.merge_left {s : R} (hs : s ≠ M) (hsQ : s ≠ Q) (h : G.Dense M s) :
    (G.merge M Q f hf hMQ).Dense Q s := by
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  exact ⟨x, y, hxy,
    fun a ha ↦ (hx _ (mass_pos_of_mergeMass_pos ha).1).trans
      (nbrMass_fst_le_merge hf hMQ hs hsQ a),
    fun b hb ↦ (hy _ (mass_pos_of_mergeMass_pos hb).2.1).trans
      (nbrMass_snd_le_merge hf hMQ hs hsQ b)⟩

end Merge

universe u

variable {R : Type*} {V : Type u} [Fintype R] [Fintype V] {G : MeasuredGraph R V} {M Q : R}

theorem Dense.symm {r s : R} : G.Dense r s → G.Dense s r :=
  fun ⟨x, y, hxy, hx, hy⟩ ↦ ⟨y, x, by linarith, hy, hx⟩

/-- One link of a chain: a dense link between two rows of `A` with the same label. -/
private def Step {C : Type*} (G : MeasuredGraph R V) (κ : R → C) (A : Finset R) (r s : R) :
    Prop :=
  r ∈ A ∧ s ∈ A ∧ r ≠ s ∧ κ r = κ s ∧ G.Dense r s

variable [DecidableEq R]

/-- Rows with a dense link can be merged. -/
theorem Dense.safe (hMQ : M ≠ Q) (h : G.Dense M Q) {m q : V} (hm : 0 < G.mass M m)
    (hq : 0 < G.mass Q q) (hadj : ¬ G.adj M m Q q) : G.Safe M Q m q := by
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  refine ⟨hadj, (sum_union_le hMQ m q).trans ?_⟩
  linarith [hx m hm, hy q hq, G.degree_le hm, G.degree_le hq]

/-- A row linked to only one other row can be merged into it. -/
theorem safe_of_leaf (hMQ : M ≠ Q) (h : ∀ s, G.Linked M s → s = Q) {m q : V}
    (hm : 0 < G.mass M m) (hq : 0 < G.mass Q q) (hadj : ¬ G.adj M m Q q) : G.Safe M Q m q := by
  refine ⟨hadj, (sum_union_le hMQ m q).trans ?_⟩
  have h0 : G.degree M m = G.nbrMass M m Q := by
    refine sum_eq_single Q (fun s _ hs ↦ sum_eq_zero fun w _ ↦ ?_) (by simp)
    by_cases hw : G.adj M m s w
    · rcases (G.mass_nonneg s w).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · exact absurd (h s ⟨m, w, hm, h0, hw⟩) hs
    · rw [ite_eq_right hw, mul_zero]
  linarith [G.nbrMass_nonneg Q q M, G.degree_le hq]

/-- **Merging along dense links and a forest.** Let `A` contain all rows with links. If rows of
`A` with the same label are joined by chains of dense links, and linked rows with different
labels are adjacent in the forest `T`, then `n` merges lead to a graph without links, where `n + 1`
is at least the number of rows in `A`. -/
private theorem hasLaw_aux {C : Type*} {T : SimpleGraph C} (hT : T.IsAcyclic) (κ : R → C)
    (n : ℕ) : ∀ (V : Type u) [Fintype V] (G : MeasuredGraph R V) (A : Finset R), #A ≤ n + 1 →
      (∀ r s, G.Linked r s → r ∈ A) → (∀ r s, G.Linked r s → κ r ≠ κ s → T.Adj (κ r) (κ s)) →
      (∀ r ∈ A, ∀ s ∈ A, κ r = κ s → Relation.ReflTransGen (G.Step κ A) r s) →
      G.HasLaw n := by
  induction n with
  | zero =>
    intro V _ G A hA hlink _ _
    exact hasLaw_zero_of_not_linked fun r s h ↦
      h.ne (card_le_one.mp hA r (hlink r s h) s (hlink s r h.symm))
  | succ n ih =>
    intro V _ G A hA hlink hTadj hchain
    by_cases hno : ∀ r s, ¬ G.Linked r s
    · exact (hasLaw_zero_of_not_linked hno).mono (Nat.zero_le _)
    push Not at hno
    obtain ⟨r₀, s₀, h₀⟩ := hno
    -- Merging `M` into `Q` leaves a graph to which the induction hypothesis applies.
    have merge_step : ∀ M ∈ A, ∀ Q ∈ A, M ≠ Q →
        (∀ m q, 0 < G.mass M m → 0 < G.mass Q q → ¬ G.adj M m Q q → G.Safe M Q m q) →
        (κ M = κ Q ∨ ((∀ s, G.Linked M s → s = Q) ∧ ∀ s ∈ A, κ M = κ s → M = s)) →
        G.HasLaw (n + 1) := by
      intro M hM Q hQ hMQ hsafe hcase
      obtain ⟨f, hf, h4, h1, h2⟩ := exists_coupling hsafe
      refine HasLaw.of_merge hf hMQ h4 h1 h2 (ih _ _ (A.erase M) ?_ ?_ ?_ ?_)
      · rw [card_erase_of_mem hM]; lia
      · intro r s h
        obtain ⟨hr, -, h | ⟨rfl, -⟩ | ⟨-, h⟩⟩ := h.of_merge hf hMQ
        exacts [mem_erase.mpr ⟨hr, hlink _ _ h⟩, mem_erase.mpr ⟨hr, hQ⟩,
          mem_erase.mpr ⟨hr, hlink _ _ h.symm⟩]
      · intro r s hl hne
        have hrs := hl.ne
        obtain ⟨-, -, h | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := hl.of_merge hf hMQ
        · exact hTadj _ _ h hne
        · rcases hcase with hc | hc
          · rw [← hc] at hne ⊢; exact hTadj _ _ h hne
          · exact absurd (hc.1 _ h).symm hrs
        · rcases hcase with hc | hc
          · rw [← hc] at hne ⊢; exact (hTadj _ _ h hne.symm).symm
          · exact absurd (hc.1 _ h) hrs
      · intro r hr s hs hrs
        rw [mem_erase] at hr hs
        -- Replacing `M` by `Q` turns a chain into a chain.
        let π : R → R := fun a ↦ if a = M then Q else a
        have hπ : ∀ a b, G.Step κ A a b → Relation.ReflTransGen
            ((G.merge M Q f hf hMQ).Step κ (A.erase M)) (π a) (π b) := by
          rintro a b ⟨ha, hb, hab, hκ, hd⟩
          by_cases haM : a = M
          · subst haM
            have hbM : b ≠ a := hab.symm
            simp only [π, ite_true, ite_eq_right hbM]
            by_cases hbQ : b = Q
            · rw [hbQ]
            rcases hcase with hc | hc
            · exact .single ⟨mem_erase.mpr ⟨hMQ.symm, hQ⟩, mem_erase.mpr ⟨hbM, hb⟩,
                Ne.symm hbQ, hc.symm.trans hκ, hd.merge_left hf hMQ hbM hbQ⟩
            · exact absurd (hc.2 b hb hκ) hab
          by_cases hbM : b = M
          · subst hbM
            simp only [π, ite_true, ite_eq_right haM]
            by_cases haQ : a = Q
            · rw [haQ]
            rcases hcase with hc | hc
            · exact .single ⟨mem_erase.mpr ⟨haM, ha⟩, mem_erase.mpr ⟨hMQ.symm, hQ⟩,
                haQ, hκ.trans hc, (hd.symm.merge_left hf hMQ haM haQ).symm⟩
            · exact absurd (hc.2 a ha hκ.symm).symm hab
          · simp only [π, ite_eq_right haM, ite_eq_right hbM]
            exact .single ⟨mem_erase.mpr ⟨haM, ha⟩, mem_erase.mpr ⟨hbM, hb⟩, hab, hκ,
              hd.merge hf hMQ haM hbM hab⟩
        have h := (hchain r hr.2 s hs.2 hrs).lift' π hπ
        simpa [π, Function.onFun, hr.1, hs.1] using h
    by_cases hinj : ∀ r ∈ A, ∀ s ∈ A, κ r = κ s → r = s
    · -- All labels are different: the links form a forest.
      have : Nonempty A := ⟨⟨r₀, hlink _ _ h₀⟩⟩
      let H : SimpleGraph A :=
        { Adj := fun a b ↦ G.Linked a b
          symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun _ h ↦ h.ne rfl⟩ }
      have hH : H.IsAcyclic := by
        refine hT.comap ⟨fun a : A ↦ κ a, fun {a b} h ↦ ?_⟩ fun a b h ↦ ?_
        · exact hTadj _ _ h fun hκ ↦ h.ne (Subtype.ext (hinj _ a.2 _ b.2 hκ))
        · exact Subtype.ext (hinj _ a.2 _ b.2 h)
      obtain ⟨⟨M, hM⟩, hleaf⟩ := exists_forall_adj_eq hH
      by_cases hMl : ∃ Q, G.Linked M Q
      · obtain ⟨Q, hMQ⟩ := hMl
        have hleaf' : ∀ s, G.Linked M s → s = Q := fun s hs ↦
          congrArg Subtype.val (hleaf ⟨s, hlink _ _ hs.symm⟩ ⟨Q, hlink _ _ hMQ.symm⟩ hs hMQ)
        exact merge_step M hM Q (hlink _ _ hMQ.symm) hMQ.ne
          (fun m q hm hq h ↦ safe_of_leaf hMQ.ne hleaf' hm hq h)
          (.inr ⟨hleaf', hinj M hM⟩)
      · push Not at hMl
        refine (ih V G (A.erase M) ?_ ?_ hTadj ?_).mono (Nat.le_succ n)
        · rw [card_erase_of_mem hM]; lia
        · intro r s h
          exact mem_erase.mpr ⟨fun hr ↦ hMl s (hr ▸ h), hlink _ _ h⟩
        · intro r hr s hs hrs
          rw [hinj r (mem_of_mem_erase hr) s (mem_of_mem_erase hs) hrs]
    · -- Two rows have the same label, so there is a dense link to merge.
      push Not at hinj
      obtain ⟨r, hr, s, hs, hκ, hrs⟩ := hinj
      rcases (hchain r hr s hs hκ).cases_head with h | ⟨b, ⟨-, hb, hrb, hκb, hd⟩, -⟩
      · exact absurd h hrs
      · exact merge_step r hr b hb hrb (fun m q hm hq h ↦ hd.safe hrb hm hq h) (.inl hκb)

/-- Let `A` contain all rows with links, and let the rows be labelled by the vertices of a forest
`T`, so that rows of `A` with the same label are joined by chains of dense links within the label,
and linked rows with different labels are adjacent in `T`. Then there is a law with the bounds for
`#A - 1` merges. -/
theorem hasLaw_of_forest_on {C : Type*} {T : SimpleGraph C} (hT : T.IsAcyclic) (κ : R → C)
    (G : MeasuredGraph R V) (A : Finset R) (hlink : ∀ r s, G.Linked r s → r ∈ A)
    (hTadj : ∀ r s, G.Linked r s → κ r ≠ κ s → T.Adj (κ r) (κ s))
    (hchain : ∀ r ∈ A, ∀ s ∈ A, κ r = κ s → Relation.ReflTransGen
      (fun a b ↦ a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ κ a = κ b ∧ G.Dense a b) r s) :
    G.HasLaw (#A - 1) :=
  hasLaw_aux hT κ _ V G A (by lia) hlink hTadj hchain

/-- `hasLaw_of_forest_on` for the set of all rows. -/
theorem hasLaw_of_forest {C : Type*} {T : SimpleGraph C} (hT : T.IsAcyclic) (κ : R → C)
    (G : MeasuredGraph R V) (hTadj : ∀ r s, G.Linked r s → κ r ≠ κ s → T.Adj (κ r) (κ s))
    (hchain : ∀ r s, κ r = κ s →
      Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ κ a = κ b ∧ G.Dense a b) r s) :
    G.HasLaw (Fintype.card R - 1) :=
  hasLaw_of_forest_on hT κ G univ (fun _ _ _ ↦ mem_univ _) hTadj
    fun r _ s _ h ↦ Relation.ReflTransGen.mono
      (fun a b hab ↦ ⟨mem_univ a, mem_univ b, hab⟩) _ _ (hchain r s h)

end MeasuredGraph

end DenseLinks

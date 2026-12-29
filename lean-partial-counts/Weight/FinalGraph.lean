import Weight.FinalMean
import Weight.FinalBuckets
import Weight.FinalSchedule

/-! # The induction on a full set of rows with deleted conflicts -/

open Finset Neutral FreeLabel
open scoped Classical
noncomputable section

namespace Weight.Final
open FreeProduct

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G H : SimpleGraph (Σ i, L i)} {μ e : (Σ i, L i) → ℝ}
  {m : ℕ} {r z : ℝ} {A : Finset R}

/-- A single error vector works for all subsets and all deletions of
conflicts. The marks are always computed in G. -/
structure Control (G : SimpleGraph (Σ i, L i)) (μ : (Σ i, L i) → ℝ)
    (r z : ℝ) (m : ℕ) (e : (Σ i, L i) → ℝ) : Prop where
  bounded : ∀ y, 0 ≤ e y ∧ e y ≤ cap m
  avoids : ∀ (y : Σ i, L i) (H : SimpleGraph (Σ i, L i)), H ≤ G →
    ∀ A : Finset R, #A = m → y.1 ∉ A →
    rho m ≤ avoidance H (nbr G y) μ z A ∧ f z (ref r m) (avoidance H (nbr G y) μ z A) ≤ e y

theorem control_one (h : Range r z) (hG : IsSystem G μ) :
    Control G μ r z 1 (fun _ => 0) := by
  refine ⟨fun _ => by norm_num [cap], ?_⟩
  intro y H _ A hA _
  obtain ⟨i,rfl⟩ := card_eq_one.mp hA
  have hu := bucket_le (mark_nonneg hG.nonneg (nbr G y))
    (load_part_le (isSystem_partial hG) univ y) i
  have hz := h.zpos
  have hl : ref r 1 ≤ avoidance H (nbr G y) μ z {i} := by
    rw [h.ref_one, avoidance, Y, count_single, count_single, mass_off, show mass μ i = 2 from hG.rows i,
      sub_div' (by positivity : z+2 ≠ 0)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hp := (h.ref_pos 1).trans_le hl
  exact ⟨(h.rho_le 1).trans hl, div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl)
    (by positivity)⟩

/-- Apply the previous stage to the original marks of each label, then
enlarge its avoiding count to retain only conflicts in the current graph.
The weights w let us use the same lemma on the final, unstripped row. -/
theorem Control.row (c : Control G μ r z m e) (h : Range r z) (hG : IsSystem G μ)
    (hH : H ≤ G) (hA : #A = m) {i : R} (hi : i ∉ A)
    {w : (Σ j, L j) → ℝ} (hw : ∀ v, 0 ≤ w v) {W : ℝ} (hs : mass w i = W) (hW : 0 < W) :
    ∃ b, rho m ≤ b ∧ b ≤ ref r m ∧
      W*b*FreeLabel.count H μ (fun _ => z) A ≤
        ∑ a, w ⟨i,a⟩ * FreeLabel.count H (off (nbr H ⟨i,a⟩) μ) (fun _ => z) A ∧
      W*f z (ref r m) b ≤ err w e i := by
  have hc (a : L i) := c.avoids ⟨i,a⟩ H hH A hA hi
  obtain ⟨b,hl,hb,hx,hf⟩ := mean (w := fun a => w ⟨i,a⟩)
    (x := fun a => Y H (nbr G ⟨i,a⟩) μ z A) (e := fun a => e ⟨i,a⟩)
    (fun _ => hw _) hs hW (count_pos (G := H) hG.nonneg (fun _ => h.zpos) A)
    h.zpos (le_trans (by norm_num) (rho_low m)) (h.rho_le m)
    (fun a => (hc a).1) (fun _ => (c.bounded _).1) (fun a => (hc a).2)
  refine ⟨b,hl,hb,hx.trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hw _)),hf⟩
  refine count_mass_mono (fun _ => h.zpos.le) A (off_nonneg hG.nonneg _) ?_
  intro v
  by_cases hv : v ∈ nbr G ⟨i,a⟩
  · rw [off, ite_eq_left hv]
    exact off_nonneg hG.nonneg _ _
  · have hn : v ∉ nbr H ⟨i,a⟩ := fun hv' => hv ⟨hv'.1,hH hv'.2⟩
    simp [off, hv, hn]

theorem Control.rows (c : Control G μ r z m e) (h : Range r z) (hG : IsSystem G μ)
    (hH : H ≤ G) (hA : #A = m+1) {N : Set (Σ i, L i)} (hs : ∑ i, mark N μ i ≤ 1) :
    ∃ b : R → ℝ, (∀ i ∈ A, Row H N μ z A b i) ∧ (∀ i ∈ A, rho m ≤ b i) ∧
      ∀ i ∈ A, Child z (ref r m) (mark N μ i) (b i) (err (off N μ) e i) := by
  have hh : strip H N ≤ G := fun _ _ h' => hH h'.1
  have aux (i : R) : ∃ t : ℝ, i ∈ A →
      Row H N μ z A (fun _ => t) i ∧ rho m ≤ t ∧
      Child z (ref r m) (mark N μ i) t (err (off N μ) e i) := by
    by_cases hi : i ∈ A
    · have hcard : #(A.erase i) = m := by rw [card_erase_of_mem hi, hA]; rfl
      have hw : mass (off N μ) i = 2-mark N μ i := by rw [mass_off, show mass μ i = 2 from hG.rows i]
      have hu := mark_nonneg hG.nonneg N
      have hW : 0 < 2-mark N μ i := by linarith [bucket_le hu hs i]
      obtain ⟨b,hl,hb,hx,hf⟩ := c.row h hG hh hcard (notMem_erase i A)
        (off_nonneg hG.nonneg N) hw hW
      have hlow := (rho_low m).trans hl
      refine ⟨b, fun _ => ⟨Row.of_sum hi ?_ hx, hl, hlow, hb, h.ref_low m, hf⟩⟩
      exact add_pos (add_pos_of_pos_of_nonneg h.zpos (hu i)) (mul_pos hW (by linarith))
    · exact ⟨0,fun h => (hi h).elim⟩
  choose b hb using aux
  exact ⟨b,fun i hi => (hb i hi).1,fun i hi => (hb i hi).2.1,fun i hi => (hb i hi).2.2⟩

def advance (G : SimpleGraph (Σ i, L i)) (μ e : (Σ i, L i) → ℝ) (m : ℕ) (y : Σ i, L i) :=
  min (cap (m+1)) (charge (source (m+1)) (mark (nbr G y) μ) (err (off (nbr G y) μ) e))

theorem Control.step (c : Control G μ r z m e) (B : Bounds z) (h : Range r z)
    (hG : IsSystem G μ) (hm : 1 ≤ m) : Control G μ r z (m+1) (advance G μ e m) := by
  have hμ := isSystem_partial hG
  have he (N : Set (Σ i, L i)) (i : R) : 0 ≤ err (off N μ) e i ∧
      err (off N μ) e i ≤ 2*(137/100) :=
    err_le (off_nonneg hG.nonneg N) (partial_off hμ N).rows (by norm_num)
      (fun x => ⟨(c.bounded x).1, (c.bounded x).2.trans (cap_bounds m).2⟩) i
  constructor
  · intro y
    exact ⟨le_min (cap_bounds _).1 (charge_nonneg (mark_nonneg hG.nonneg _)
      (load_part_le hμ univ y) (fun i => (he _ i).1) (source_nonneg _)), min_le_left _ _⟩
  intro y H hH A hA _
  have hs := load_part_le hμ univ y
  obtain ⟨b,hr,hl,hc⟩ := c.rows h hG hH hA hs
  obtain ⟨l,M,hM,hprev⟩ := rho_step hm
  have hf := floor_step B hG.nonneg h.zpos hs hr hM (fun i hi => hprev.trans (hl i hi))
  obtain ⟨X,hX⟩ := h.budget hm
  exact ⟨hf, le_min (h.cap_le (by omega) hf) (charge_step B hG.nonneg h.zpos hs hr
    (he _) hc hX (h.ref_pos _).le (h.rec_eq m))⟩

end Weight.Final

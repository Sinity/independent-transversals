import Total.Spread

/-!
# One step of the equality case

`trace` is the equality case of the avoidance bound for marks of mass one: the marks are half of one
row, they have no conflicts in the given rows, and every other label of this row has load one and
satisfies the same equality with one row less.
-/

open Finset Function FreeLabel NTCoeff Neutral
open scoped Classical
namespace Total.Row

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-- A count depends only on the masses in the given rows. -/
theorem count_congr {m' : (Σ r, L r) → ℝ} {z z' : R → ℝ} {B : Finset R}
    (hm : ∀ v : Σ r, L r, v.1 ∈ B → m v = m' v) (hz : ∀ j ∈ B, z j = z' j) :
    FreeLabel.count G m z B = FreeLabel.count G m' z' B := by
  simp only [FreeLabel.count, total, mul_one]
  refine sum_congr rfl fun x _ ↦ ?_
  have : ∏ r, factor m z B r (x r) = ∏ r, factor m' z' B r (x r) := by
    refine prod_congr rfl fun r _ ↦ ?_
    cases x r with
    | none =>
      simp only [factor]
      split_ifs with h
      exacts [hz r h, rfl]
    | some a =>
      simp only [factor]
      split_ifs with h
      exacts [hm ⟨r, a⟩ h, rfl]
  rw [this]

omit [Fintype R] in
lemma mark_eq_zero (hm : ∀ v, 0 ≤ m v) {S : Set (Σ r, L r)} {j : R} (h : mark S m j = 0) (c : L j)
    (hc : (⟨j, c⟩ : Σ r, L r) ∈ S) : m ⟨j, c⟩ = 0 := by
  have := (sum_eq_zero_iff_of_nonneg fun a _ ↦ by
    show 0 ≤ if (⟨j, a⟩ : Σ r, L r) ∈ S then m ⟨j, a⟩ else 0
    split_ifs; exacts [hm _, le_rfl]).mp h c (mem_univ c)
  rwa [ite_eq_left hc] at this

omit [Fintype R] in
lemma mark_zero_of {S : Set (Σ r, L r)} {j : R}
    (h : ∀ c, (⟨j, c⟩ : Σ r, L r) ∈ S → m ⟨j, c⟩ = 0) : mark S m j = 0 :=
  sum_eq_zero fun c _ ↦ by split_ifs with hc; exacts [h c hc, rfl]

/-- Marked labels without a loss have no conflicts of positive mass. -/
theorem dead_of_strip (hm : ∀ v, 0 ≤ m v) {z : R → ℝ} (hz : ∀ r, 0 < z r) {S : Set (Σ r, L r)}
    {A : Finset R} (h : FreeLabel.count (strip G S) m z A ≤ FreeLabel.count G m z A)
    {v w : Σ r, L r} (hv : v ∈ S) (hvA : v.1 ∈ A) (hwA : w.1 ∈ A) (hv0 : 0 < m v) (hw0 : 0 < m w)
    (hvw : w ∈ nbr G v) : False := by
  refine absurd h (not_le.mpr ?_)
  simp only [FreeLabel.count, total, mul_one]
  obtain ⟨i, a⟩ := v
  obtain ⟨k, b⟩ := w
  have hki : k ≠ i := hvw.1
  have hz' := fun r ↦ (hz r).le
  let x : ∀ r, Option (L r) := update (update (fun _ ↦ none) i (some a)) k (some b)
  have xi : x i = some a := by simp only [x]; rw [update_of_ne hki.symm, update_self]
  have xk : x k = some b := by simp only [x]; rw [update_self]
  have xo (r : R) (h1 : r ≠ i) (h2 : r ≠ k) : x r = none := by
    simp only [x]; rw [update_of_ne h2, update_of_ne h1]
  refine sum_lt_sum (fun y _ ↦ ?_) ⟨x, mem_univ _, ?_⟩
  · have hp := prod_factor_nonneg (A := A) hm hz' y
    by_cases hc : Compatible G y
    · have : Compatible (strip G S) y := fun r s hrs a ha b hb hadj ↦ hc r s hrs a ha b hb hadj.1
      rw [ite_eq_left hc, ite_eq_left this]
    · rw [ite_eq_right hc]
      split_ifs
      exacts [hp, le_rfl]
  · have h1 : ¬ Compatible G x := fun hc ↦ hc i k hki.symm a xi b xk hvw.2
    have h2 : Compatible (strip G S) x := by
      intro r s hrs c hc d hd hadj
      by_cases ri : r = i
      · subst ri
        have : a = c := Option.some.inj (xi.symm.trans hc)
        subst this
        exact hadj.2.1 hv
      by_cases rk : r = k
      · by_cases si : s = i
        · subst si
          have : a = d := Option.some.inj (xi.symm.trans hd)
          subst this
          exact hadj.2.2 hv
        · have := xo s si fun h ↦ hrs (rk.trans h.symm)
          rw [Option.mem_def, this] at hd
          simp at hd
      · rw [Option.mem_def, xo r ri rk] at hc
        simp at hc
    rw [ite_eq_right h1, ite_eq_left h2]
    refine prod_pos fun r _ ↦ ?_
    by_cases ri : r = i
    · subst ri; rw [xi]; simp only [factor]; rwa [ite_eq_left hvA]
    by_cases rk : r = k
    · subst rk; rw [xk]; simp only [factor]; rwa [ite_eq_left hwA]
    rw [xo r ri rk]
    simp only [factor]
    split_ifs
    exacts [hz r, one_pos]

lemma poly_one {ι : Type*} [DecidableEq ι] {s : Finset ι} {k : ι} (hk : k ∈ s) {u : ι → ℝ}
    (uk : u k = 1) (hu : ∀ j ∈ s, j ≠ k → u j = 0) (W : Finset ι → ℝ) (t : ℝ) :
    poly s u W t = W ∅ + t * W {k} := by
  have h : ({∅, {k}} : Finset (Finset ι)) ⊆ s.powerset := by
    intro B hB
    rcases mem_insert.mp hB with rfl | hB
    · exact empty_mem_powerset _
    · rw [mem_singleton.mp hB]; exact mem_powerset.mpr (singleton_subset_iff.mpr hk)
  rw [poly, ← sum_subset h, sum_pair (singleton_ne_empty k).symm]
  · simp [uk]
  · intro B hB hB'
    have : ∃ j ∈ B, j ≠ k := by
      by_contra hn
      push Not at hn
      rcases B.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
      · exact hB' (by simp)
      · refine hB' (mem_insert_of_mem (mem_singleton.mpr ?_))
        rw [eq_singleton_iff_unique_mem]
        exact ⟨hn j hj ▸ hj, hn⟩
    obtain ⟨j, hj, hjk⟩ := this
    rw [prod_eq_zero hj (by rw [hu j (mem_powerset.mp hB hj) hjk, mul_zero]), zero_mul]

section transfer
variable {S : Set (Σ r, L r)} {B : Finset R}

omit [Fintype R] in
lemma mark_strip {v : Σ r, L r} (hv : v ∉ S) {j : R}
    (hj : ∀ c, (⟨j, c⟩ : Σ r, L r) ∈ S → m ⟨j, c⟩ = 0) :
    mark (nbr (strip G S) v) (off S m) j = mark (nbr G v) m j := by
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases hc : (⟨j, c⟩ : Σ r, L r) ∈ S
  · simp [off, hc, hj c hc]
  · simp only [nbr, strip, off, hc, hv, Set.mem_ofPred_eq, not_false_eq_true, and_true, ite_false]
    congr

omit [Fintype R] in
lemma room_strip (h2 : ∀ j ∈ B, mass m j = 2)
    (hB : ∀ j ∈ B, ∀ c, (⟨j, c⟩ : Σ r, L r) ∈ S → m ⟨j, c⟩ = 0) :
    room (strip G S) (off S m) B = room G m B := by
  have hmass (j) (hj : j ∈ B) : mass (off S m) j = mass m j := by
    rw [mass_off, mark_zero_of (hB j hj), sub_zero]
  have hlk (i) (hi : i ∈ B) (j) (hj : j ∈ B) : lk (strip G S) (off S m) i j = lk G m i j := by
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases ha : (⟨i, a⟩ : Σ r, L r) ∈ S
    · rw [hB i hi a ha, off, ite_eq_left ha, zero_mul, zero_mul]
    · rw [mark_strip ha (hB j hj), off, ite_eq_right ha]
  unfold room spare
  rw [sum_congr rfl fun j hj ↦ by rw [hmass j hj], prod_congr rfl fun j hj ↦ by rw [hmass j hj],
    sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ hlk i hi j hj]

lemma count_transfer {r : ℝ}
    (hB : ∀ j ∈ B, ∀ c, (⟨j, c⟩ : Σ r, L r) ∈ S → m ⟨j, c⟩ = 0) :
    FreeLabel.count (strip G S) (off S m) (vac (r/(1-r)) (off S m)) B =
      FreeLabel.count G m (vac (r/(1-r)) m) B := by
  rw [count_strip_off]
  refine count_congr (fun v hv ↦ ?_) fun j hj ↦ ?_
  · unfold off
    split_ifs with h
    exacts [(hB v.1 hv v.2 h).symm, rfl]
  · unfold vac; rw [mass_off, mark_zero_of (hB j hj), sub_zero]

lemma count_transfer_off {r : ℝ} {b : Σ r, L r} (hb : b ∉ S)
    (hB : ∀ j ∈ B, ∀ c, (⟨j, c⟩ : Σ r, L r) ∈ S → m ⟨j, c⟩ = 0) :
    FreeLabel.count (strip G S) (off (nbr (strip G S) b) (off S m)) (vac (r/(1-r)) (off S m)) B =
      FreeLabel.count G (off (nbr G b) m) (vac (r/(1-r)) m) B := by
  rw [off_comm, count_strip_off]
  refine count_congr (fun v hv ↦ ?_) fun j hj ↦ ?_
  · by_cases h : v ∈ S
    · simp [off, h, hB v.1 hv v.2 h]
    · simp only [off, h, nbr, strip, hb, Set.mem_ofPred_eq, not_false_eq_true, and_true, ite_false]
      congr
  · unfold vac; rw [mass_off, mark_zero_of (hB j hj), sub_zero]

end transfer

/-- **One step of the equality case.** -/
theorem trace {r : ℝ} (hr : Range r) (h : Partial G m) {S : Set (Σ r, L r)} {A : Finset R}
    (hm : ∀ j ∈ A, mass m j = 2) (hroom : room G m A = 1) (hS : ∑ j ∈ A, mark S m j = 1)
    (heq : Eq1 r G m A S) :
    ∃ k ∈ A, mark S m k = 1 ∧ (∀ j ∈ A, j ≠ k → mark S m j = 0) ∧
      (∀ v ∈ S, v.1 ∈ A → 0 < m v → ∀ w ∈ nbr G v, w.1 ∈ A → m w = 0) ∧
      ((A.erase k).Nonempty → room G m (A.erase k) = 1 ∧ ∀ b, (⟨k, b⟩ : Σ r, L r) ∉ S →
        0 < m ⟨k, b⟩ → ∑ j ∈ A.erase k, mark (nbr G ⟨k, b⟩) m j = 1 ∧
          Eq1 r G m (A.erase k) (nbr G ⟨k, b⟩)) := by
  have h0 := hr.pos
  have h1 := hr.lt_one
  have hu0 := mark_nonneg h.nonneg S
  have hz := vac_pos (div_pos h0 (sub_pos.mpr h1)) h.rows
  have hd := del_pos h0 #A
  have hA0 : 0 < (1-r) + del r #A := by linarith
  have hstrip := count_le_strip (G := G) (A := A) h.nonneg (fun k ↦ (hz k).le) S
  obtain ⟨k, hk, uk⟩ : ∃ k ∈ A, 0 < mark S m k := by
    by_contra hn
    push Not at hn
    have := sum_nonpos hn
    linarith
  have uo (j : R) (hj : j ∈ A) (hjk : j ≠ k) : mark S m j = 0 := by
    by_contra hn
    have h2 := spread hr h S hm hroom hS hk hj hjk.symm uk ((hu0 j).lt_of_ne' hn)
    have h3 := mul_le_mul_of_nonneg_left hstrip hA0.le
    unfold Eq1 at heq
    linarith
  have uk1 : mark S m k = 1 := by
    rw [← hS, sum_eq_single_of_mem k hk uo]
  have hB : ∀ j ∈ A.erase k, ∀ c, (⟨j, c⟩ : Σ r, L r) ∈ S → m ⟨j, c⟩ = 0 := fun j hj c hc ↦
    mark_eq_zero h.nonneg (uo j (mem_of_mem_erase hj) (ne_of_mem_erase hj)) c hc
  have hW := rest_pos S A h0 h1 h
  have p1 := poly_marked (G := G) (m := m) S A h0 h1
  have p2 := poly_off (G := G) (m := m) S A h0 h1
  rw [poly_one hk uk1 uo] at p1 p2
  obtain ⟨n, hn⟩ : ∃ n, #A = n+1 := ⟨#A - 1, by have := card_pos.mpr ⟨k, hk⟩; omega⟩
  have hc : #(A.erase k) = n := by rw [card_erase_of_mem hk, hn]; rfl
  have hrel := del_rel h0 n
  have ident : ((1-r) + del r #A)*r + (1-r) = (1-((1-r) + del r #A)) * (1/r - r + del r n) := by
    have hrr : r * (1/r) = 1 := by field_simp
    rw [hn]
    linear_combination hrel - hrr
  have hA2 : 0 < 1-((1-r) + del r #A) := by
    have := (del_anti h0 h1.le (show 1 ≤ #A by omega)).trans_lt
      (show del r 1 < r by rw [del_one h0, div_lt_iff₀ (by positivity)]; nlinarith [pow_pos h0 3])
    linarith
  unfold Eq1 at heq
  rw [p2] at heq
  have h3 := mul_le_mul_of_nonneg_left hstrip hA0.le
  rw [p1] at h3
  -- the deletion of row `k` without the marked labels is an equality
  have hW0 : rest r G m S A ∅ ≤ (1/r - r + del r n) * rest r G m S A {k} := by
    have : (1-((1-r) + del r #A)) * rest r G m S A ∅ ≤
        (1-((1-r) + del r #A)) * ((1/r - r + del r n) * rest r G m S A {k}) := by
      rw [← mul_assoc, ← ident]; linarith
    exact le_of_mul_le_mul_left this hA2
  have mk : mass (off S m) k = 1 := by rw [mass_off, hm k hk, uk1]; norm_num
  have deadOf (hge : (1/r - r + del r n) * rest r G m S A {k} ≤ rest r G m S A ∅) :
      ∀ v ∈ S, v.1 ∈ A → 0 < m v → ∀ w ∈ nbr G v, w.1 ∈ A → m w = 0 := by
    intro v hv hvA hv0 w hw hwA
    by_contra hne
    refine dead_of_strip h.nonneg hz (S := S) (A := A) ?_ hv hvA hwA hv0
      ((h.nonneg w).lt_of_ne' hne) hw
    have h4 := mul_le_mul_of_nonneg_left hge hA2.le
    rw [← mul_assoc, ← ident] at h4
    refine le_of_mul_le_mul_left ?_ hA0
    rw [p1]
    linarith
  rcases (A.erase k).eq_empty_or_nonempty with he | hne
  · refine ⟨k, hk, uk1, uo, deadOf ?_, fun h ↦ absurd he h.ne_empty⟩
    have hAk : A = {k} := by rw [← insert_erase hk, he]; rfl
    have : n = 0 := by rw [← hc, he, card_empty]
    rw [rest_empty, rest_single, he, this, FreeLabel.count_empty, del, hAk, count_single,
      vac_add h0 h1, mk]
    linarith
  -- the spare capacity
  have hsp : 1 ≤ spare G m A := by
    rw [room, prod_congr rfl fun j hj ↦ by rw [hm j hj]] at hroom
    norm_num only [prod_const_one, mul_one] at hroom
    have : 1 ≤ max (spare G m A) 0 := by simpa using hroom
    rcases le_max_iff.mp this with h | h
    · exact h
    · linarith
  have hB2 : ∀ j ∈ A.erase k, mass m j = 2 := fun j hj ↦ hm j (mem_of_mem_erase hj)
  have h' := h.strip S
  have hstep := spare_step h S hk hS.le
  have hfree := free_nonneg h' (A.erase k) k
  rw [mk] at hstep hfree
  have hr' : ∑ j ∈ A.erase k, lk (strip G S) (off S m) k j ≤
      mass (off S m) k * room (strip G S) (off S m) (A.erase k) := by
    rw [mk, one_mul, room, prod_eq_one fun j hj ↦ ?_, mul_one]
    · exact le_min (by linarith) (le_max_of_le_left (by linarith))
    · rw [mass_off, mark_zero_of (hB j hj), hB2 j hj]; norm_num
  have key := deletion_eq hr hk hne h' (by rw [mk]; exact one_pos) hr' (by
    rw [hc, mk, mul_one, ← rest_empty (r := r) (G := G) (m := m) S A, ← rest_single]; exact hW0)
  rw [hc, mk, mul_one, ← rest_empty (r := r) (G := G) (m := m) S A, ← rest_single, room_strip hB2 hB] at key
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨k, hk, uk1, uo, deadOf k1, fun _ ↦ ⟨k2, fun b hb hb0 ↦ ?_⟩⟩
  obtain ⟨l1, l2⟩ := k3 b (by rwa [off, ite_eq_right hb])
  refine ⟨?_, ?_⟩
  · rw [← l1]
    exact sum_congr rfl fun j hj ↦ (mark_strip hb (hB j hj)).symm
  · unfold Eq1 at l2 ⊢
    rwa [count_transfer hB, count_transfer_off hb hB] at l2

end Total.Row

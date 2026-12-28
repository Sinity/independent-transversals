import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting placements by a search

A host has eight rows with two ports each. It is given by the list of the mates of the ports, where port
`(i, b)` has the number `2 i + b` and `16` means that there is no mate. `W` counts the choices of `n` ports
with prescribed relations between any two of them. `go` computes it with bit masks.
-/

open Finset

namespace Marks.Identity

/-- A port: a row and one of its two labels. -/
abbrev Port := Fin 8 × Bool

/-- The number of a port. -/
def code (x : Port) : ℕ := 2 * x.1.val + cond x.2 1 0

lemma code_lt (x : Port) : code x < 16 := by revert x; decide +kernel

lemma code_inj : Function.Injective code := by
  intro x y; revert x y; decide +kernel

/-- The ports `x` and `y` are in conflict in the host `t`. -/
def adj (t : List ℕ) (x y : Port) : Bool := t.getD (code x) 17 == code y

/-- The relations between two ports. `0`: the same row. `1`: different rows and no conflict. `2`:
different rows and a conflict. -/
def rel (t : List ℕ) (k : ℕ) (x y : Port) : Bool :=
  match k with
  | 0 => x.1 == y.1
  | 1 => !(x.1 == y.1) && !adj t x y
  | _ => !(x.1 == y.1) && adj t x y

/-- The choices of `n` ports in the sets `c i` with the relations `C i j` for `i < j`. -/
def W (t : List ℕ) (n : ℕ) (c : ℕ → Port → Bool) (C : ℕ → ℕ → ℕ) : ℕ :=
  #{x : Fin n → Port | (∀ i : Fin n, c i (x i) = true) ∧
    ∀ i j : Fin n, i < j → rel t (C i j) (x i) (x j) = true}

lemma W_succ (t : List ℕ) (n : ℕ) (c : ℕ → Port → Bool) (C : ℕ → ℕ → ℕ) :
    W t (n + 1) c C = ∑ p, if c 0 p then
      W t n (fun i q ↦ c (i + 1) q && rel t (C 0 (i + 1)) p q) (fun i j ↦ C (i + 1) (j + 1)) else 0 := by
  rw [W, card_filter, ← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Port).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · rw [W, card_filter]
    refine sum_congr rfl fun x _ ↦ if_congr ?_ rfl rfl
    simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
      Fin.val_succ, Bool.and_eq_true, hp, true_and, lt_self_iff_false, Fin.succ_pos,
      Fin.succ_lt_succ_iff, Fin.not_lt_zero, false_imp_iff, true_imp_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun i ↦ ⟨h1 i, h2 i⟩, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨fun i ↦ (h1 i).1, fun i ↦ (h1 i).2, h3⟩
  · refine sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ hp ?_
    simpa using h.1 0

/-! ### The program -/

/-- The number of a port and the masks of the ports in the three relations to it. -/
abbrev Entry := ℕ × ℕ × ℕ × ℕ

/-- `f n`, where `n` is evaluated first. -/
def force (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => f 0
  | k + 1 => f (Nat.succ k)

lemma force_eq (n : ℕ) (f : ℕ → ℕ) : force n f = f n := by cases n <;> rfl

/-- Bit `p` of `c`. -/
def bit (c p : ℕ) : ℕ := Nat.land (Nat.shiftRight c p) 1

lemma bit_eq (c p : ℕ) : bit c p = if c.testBit p then 1 else 0 := by
  have h : c.testBit p = (1 &&& c >>> p != 0) := rfl
  change c >>> p &&& 1 = _
  rw [h, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (c >>> p) with h | h <;> simp [h]

def pop (c : ℕ) : List Entry → ℕ
  | [] => 0
  | e :: l => Nat.add (bit c e.1) (pop c l)

def pick (e : Entry) : ℕ → ℕ
  | 0 => e.2.1
  | 1 => e.2.2.1
  | _ => e.2.2.2

def cut (e : Entry) : List ℕ → List ℕ → (List ℕ → ℕ) → ℕ
  | k :: ks, c :: cs, f => force (Nat.land c (pick e k)) fun c' ↦ cut e ks cs fun l ↦ f (c' :: l)
  | _, _, f => f []

def each (c : ℕ) (f : Entry → ℕ) : List Entry → ℕ
  | [] => 0
  | e :: l => Nat.add (cond (Nat.beq (bit c e.1) 1) (f e) 0) (each c f l)

def go (tab : List Entry) : List (List ℕ) → List ℕ → ℕ
  | k :: ks, c :: cs =>
    match ks with
    | [] => pop c tab
    | _ :: _ => each c (fun e ↦ cut e k cs (go tab ks)) tab
  | _, _ => 1

/-- The relations between the positions as lists. -/
def tri : ℕ → (ℕ → ℕ → ℕ) → List (List ℕ)
  | 0, _ => []
  | n + 1, C => (List.range n).map (fun j ↦ C 0 (j + 1)) :: tri n fun i j ↦ C (i + 1) (j + 1)

/-- The ports in the order of their numbers. -/
def ports : List Port := (List.finRange 8).flatMap fun i ↦ [(i, false), (i, true)]

lemma sum_ports (f : Port → ℕ) : ∑ p, f p = (ports.map f).sum := by
  have h : (univ : Finset Port) = ports.toFinset := by decide +kernel
  rw [h, List.sum_toFinset _ (by decide +kernel)]

/-- The table is correct for the host `t`. -/
def tabOK (t : List ℕ) (tab : List Entry) : Bool :=
  tab.map (·.1) == ports.map code && (ports.zip tab).all fun a ↦ ports.all fun q ↦
    (Nat.beq (bit a.2.2.1 (code q)) 1 == rel t 0 a.1 q) &&
    (Nat.beq (bit a.2.2.2.1 (code q)) 1 == rel t 1 a.1 q) &&
    (Nat.beq (bit a.2.2.2.2 (code q)) 1 == rel t 2 a.1 q)

/-- An entry is correct for a port. -/
def EntryOK (t : List ℕ) (p : Port) (e : Entry) : Prop :=
  e.1 = code p ∧ ∀ k q, (pick e k).testBit (code q) = rel t k p q

lemma beq_bit (c p : ℕ) : Nat.beq (bit c p) 1 = c.testBit p := by
  rw [bit_eq]; cases c.testBit p <;> rfl

lemma ports_mem (p : Port) : p ∈ ports := by revert p; decide +kernel

lemma entry_ok {t : List ℕ} {tab : List Entry} (h : tabOK t tab = true) :
    List.Forall₂ (EntryOK t) ports tab := by
  rw [tabOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hl : ports.length = tab.length := by simpa using (congrArg List.length h1).symm
  rw [List.forall₂_iff_zip]
  refine ⟨hl, fun {p e} he ↦ ?_⟩
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp h2 _ he)
  refine ⟨?_, fun k q ↦ ?_⟩
  · have h4 : List.Forall₂ (fun (p : Port) (e : Entry) ↦ e.1 = code p) ports tab := by
      have := List.forall₂_eq_eq_eq ▸ h1
      rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at h1
      exact h1.flip
    exact (List.forall₂_iff_zip.mp h4).2 he
  · have h4 := h3 q (ports_mem q)
    simp only [Bool.and_eq_true, beq_iff_eq, beq_bit] at h4
    match k with
    | 0 => exact h4.1.1
    | 1 => exact h4.1.2
    | k + 2 => exact h4.2

lemma each_eq {t : List ℕ} (c : ℕ) (f : Entry → ℕ) (g : Port → ℕ) {l : List Port} {tab : List Entry}
    (h : List.Forall₂ (EntryOK t) l tab) (hf : ∀ p e, EntryOK t p e → f e = g p) :
    each c f tab = (l.map fun p ↦ if c.testBit (code p) then g p else 0).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [each, ih, List.map_cons, List.sum_cons, beq_bit, h.1, hf _ _ h]
    cases c.testBit _ <;> rfl

lemma pop_eq {t : List ℕ} (c : ℕ) {l : List Port} {tab : List Entry}
    (h : List.Forall₂ (EntryOK t) l tab) :
    pop c tab = (l.map fun p ↦ if c.testBit (code p) then 1 else 0).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [pop, ih, List.map_cons, List.sum_cons, bit_eq, h.1]; rfl

lemma cut_eq (e : Entry) (k c : ℕ → ℕ) (l : List ℕ) (f : List ℕ → ℕ) :
    cut e (l.map k) (l.map c) f = f (l.map fun i ↦ c i &&& pick e (k i)) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, cut, force_eq, ih]; rfl

theorem go_eq {t : List ℕ} {tab : List Entry} (h : tabOK t tab = true) (n : ℕ) (c : ℕ → ℕ)
    (C : ℕ → ℕ → ℕ) : go tab (tri n C) ((List.range n).map c) =
      W t n (fun i q ↦ (c i).testBit (code q)) C := by
  have ht := entry_ok h
  induction n generalizing c C with
  | zero => simp [tri, go, W]
  | succ n ih =>
    rw [W_succ, sum_ports]
    have hr : (List.range (n + 1)).map c = c 0 :: (List.range n).map fun i ↦ c (i + 1) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    rw [hr]
    cases n with
    | zero =>
      change pop (c 0) tab = _
      rw [pop_eq _ ht]
      simp [W]
    | succ n =>
      change each (c 0) (fun e ↦ cut e _ _ (go tab (tri (n + 1) fun i j ↦ C (i + 1) (j + 1)))) tab = _
      refine each_eq _ _ _ ht fun p e he ↦ ?_
      rw [cut_eq, ih]
      congr 1
      funext i q
      rw [Nat.testBit_and, he.2]

end Marks.Identity

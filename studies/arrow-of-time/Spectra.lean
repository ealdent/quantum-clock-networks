import Std

/-!
Stationary energy matching in a simultaneous data-energy basis, and
entropy of a finite direct sum of flat Schmidt blocks.

This file is algebraic. It assumes a log functional with the product law
on nonzero arguments (or positive weights in applications). For real
scalars, x ↦ log |x| with any finite value at zero has this law. The
spectrum of the chosen physical partial trace is derived in the paper.
-/
open Lean.Grind
namespace ArrowSpectra
variable {R : Type} [CommRing R] {ι : Type}

section Matching
variable (E : ι → Nat) (f : ι → R)

def history (n : Nat) (i : ι) := if n = E i then f i else 0

theorem stationary (n : Nat) (i : ι) (weight : Nat → R) :
    (weight (E i) - weight n) * history E f n i = 0 := by
  unfold history
  split
  · subst n; grind
  · grind

/-- Clock amplitudes in one column have a single occupied energy.
No assumption on the chosen dual clock row is needed. -/
theorem condition (ns : List Nat) (nd : ns.Nodup) (i : ι) (phase : Nat → R) :
    (ns.map fun n => phase n * history E f n i).sum =
    if E i ∈ ns then phase (E i) * f i else 0 := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih ht]
    by_cases h : n = E i
    · subst n
      simp [history, hn]; grind
    · simp [history,h,Ne.symm h]; grind

/-- A clock discards coherences only between unequal energy levels.
'dual' can be chosen as complex conjugation. -/
theorem trace_clock (ns : List Nat) (nd : ns.Nodup) (i j : ι)
    (hi : E i ∈ ns) (dual : R → R) (z : dual 0 = 0) :
    (ns.map fun n => dual (history E f n j) * history E f n i).sum =
      if E i = E j then dual (f j) * f i else 0 := by
  rw [condition E f ns nd i (fun n => dual (history E f n j)), if_pos hi]
  by_cases h : E i = E j <;> simp [history,h,z] <;> grind

/-- A shift of clock origin is invisible to every resonant matrix
element. Complementary phases are inverse on the supporting energy. -/
theorem origin (phase dualPhase : Nat → R)
    (norm : ∀ n, dualPhase n * phase n = 1) (i j : ι) (w : R)
    (resonance : E i ≠ E j → w = 0) :
    dualPhase (E i) * w * phase (E j) = w := by
  by_cases he : E i = E j
  · rw [he]
    have h := norm (E j)
    calc
      _ = (dualPhase (E j) * phase (E j))*w := by grind
      _ = w := by rw [h]; grind
  · rw [resonance he]; grind
end Matching

section Blocks
/-- Use an explicit natural-number embedding to keep all ring
identities independent of a particular implementation of the reals. -/
def count (R : Type) [CommRing R] : Nat → R
  | 0 => 0
  | k+1 => count R k + 1

variable (lg : R → R) (q : Nat)

def flat (k : Nat) (p : R) : List R := List.replicate (q^k) p

def S (ws : List R) := (ws.map fun p => -(p*lg p)).sum

theorem block (k : Nat) (p : R) :
    S lg (flat q k p) = -((count R (q^k)*p)*lg p) := by
  unfold S flat
  generalize q^k = d
  induction d with
  | zero => simp [count]; grind
  | succ d ih =>
    rw [List.replicate_succ,List.map_cons,List.sum_cons,ih,count]
    grind

theorem appendS (l m : List R) : S lg (l++m) = S lg l + S lg m := by
  induction l with
  | nil => simp [S]; grind
  | cons a l ih =>
    unfold S at *
    rw [List.cons_append,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
    grind

/-- A block of q^k equal eigenvalues has total weight p. -/
def IsBlock (k : Nat) (p e : R) : Prop :=
  (count R (q^k)) * e = p ∧ count R (q^k) ≠ 0 ∧
  lg (count R (q^k)) = count R k * lg (count R q)

variable (mulLog : ∀ x y, x ≠ 0 → y ≠ 0 → lg (x*y) = lg x + lg y)

include mulLog in
theorem refine_block (k : Nat) (p e : R) (h : IsBlock lg q k p e) :
    S lg (flat q k e) = -(p*lg p) + p*count R k*lg (count R q) := by
  rw [block,h.1]
  by_cases he : e = 0
  · have hp := h.1
    rw [he] at hp
    have : p = 0 := by grind
    rw [this]; grind
  · have hh : lg p = count R k*lg (count R q) + lg e := by
      rw [← h.1,mulLog _ _ h.2.1 he,h.2.2]
    rw [hh]; grind

/-- The entire reindexed spectrum, including zeros if supported. -/
def spectrum (xs : List ι) (k : ι → Nat) (e : ι → R) :=
  xs.flatMap fun i => flat q (k i) (e i)

include mulLog in
theorem end_gain (xs : List ι) (k₀ k₁ : ι → Nat) (p e₀ e₁ : ι → R)
    (h₀ : ∀ i, IsBlock lg q (k₀ i) (p i) (e₀ i))
    (h₁ : ∀ i, IsBlock lg q (k₁ i) (p i) (e₁ i)) :
    S lg (spectrum q xs k₁ e₁) - S lg (spectrum q xs k₀ e₀) =
     (xs.map fun i => p i * (count R (k₁ i) - count R (k₀ i))).sum *
        lg (count R q) := by
  induction xs with
  | nil => simp [spectrum,S]; grind
  | cons a xs ih =>
    have h : ∀ (k : ι → Nat) (e : ι → R),
       spectrum q (a::xs) k e = flat q (k a) (e a) ++ spectrum q xs k e := by
      intros; simp [spectrum]
    rw [h,h,appendS,appendS,refine_block lg q mulLog _ _ _ (h₁ a),
      refine_block lg q mulLog _ _ _ (h₀ a),List.map_cons,List.sum_cons]
    grind
end Blocks

#print axioms stationary
#print axioms condition
#print axioms trace_clock
#print axioms origin
#print axioms block
#print axioms appendS
#print axioms refine_block
#print axioms end_gain
end ArrowSpectra

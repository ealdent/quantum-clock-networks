import Formal.ClockCloningKraus

/-!
Separate ordinary energy shifts. In one such sector the modular
residue q determines the second output and fixes the first output
once the input is given. This gives a row of exactly one wrap type.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

omit [NeZero d] in
theorem level (s : Shift d) (i j k : ZMod d) :
    label i j k = s ↔ (s.val:ℝ) = Witness.shift i j + k.val := by
  rw [Subtype.ext_iff]
  change charge i j k = s.val ↔ _
  rw [← Int.cast_inj (α:=ℝ),charge,Witness.shift]
  push_cast
  constructor <;> intro h <;> linarith

def groupAt (s : Shift d) (q : ZMod d) :=
  if (s.val:ℝ) = -(q.val:ℝ) + (q+residue s).val then stays q else wraps q

theorem one_group (s : Shift d) (q i : ZMod d)
    (e : label i (i-q) (q + residue s) = s) : i ∈ groupAt s q := by
  rw [level,shift_eq] at e
  unfold groupAt
  split
  next k =>
    simp only [stays,mem_filter,mem_univ,true_and]
    by_contra! t
    rw [if_pos t] at e
    linarith [Ensemble.dp d]
  next k =>
    simp only [wraps,mem_filter,mem_univ,true_and]
    by_contra t
    rw [if_neg t] at e
    exact k e

def cut (A : Matrix3 d) (s : Shift d) (i j k : ZMod d) :=
  if label i j k = s then A i j k else 0

def packet (A : Matrix3 d) (s : Shift d) : Piece d where
  group := groupAt s
  side q := by unfold groupAt; split <;> tauto
  z q i := cut A s i (i-q) (q + residue s)
  off q i h := if_neg (fun e => h (one_group s q i e))

variable (A : Matrix3 d) (s : Shift d)

theorem isolated {L : Type} [AddCommMonoid L] (i k : ZMod d) (f : ℂ → L) (g : f 0 = 0) :
    ∑ j, f (cut A s i j k) = f ((packet A s).z (k-residue s) i) := by
  rw [sum_eq_single_of_mem (i-(k-residue s)) (mem_univ _)]
  · simp only [packet,sub_add_cancel]
  intro j _ v
  rw [cut,if_neg (fun u => v (first_unique u)),g]

end ClockNetwork.Cloning

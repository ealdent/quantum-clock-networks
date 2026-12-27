import Formal.ClockWalkProbeLetters

/-!
The second amplitude never vanishes on a nonempty word with unequal neighbors. A one-line invariant records the last letter without bounding the length of the word.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open scoped Matrix ComplexConjugate
variable {x y : ℂ} {a b : ZMod 5} {i j : Fin 4} {l : List (Fin 4)}

def Reduced {E : Type} (w : List E) := w.IsChain (· ≠ ·)

def Tracked (i : Letter) (z : Qubit) :=
  ∃ u v, Rep (z 0) u ∧ Rep (z 1) v ∧ v ≠ 0 ∧ 2*u + ink i*v = 0

theorem nonzero {u v : ZMod 5} (a : u ≠ 0) (b : v ≠ 0) : u*v ≠ 0 := by
  revert u v
  decide

theorem pass (i : Letter) {z : Qubit} (h : Rep (z 0) a) (g : Rep (z 1) b)
    (u : 2*a+ink i*b ≠ 0) : Tracked i (raw i *ᵥ z) := by
  have r : Rep 2 2 := by simpa using integer 2
  have c : 2*(2*a+ink i*b)+ink i*(back i*a+(-2)*b) = 0 := by
    have e : (5:ZMod 5) = 0 := by decide
    linear_combination a * ink_unit i + a * e
  refine ⟨2*a+ink i*b,back i*a+(-2)*b,?_,?_,?_,c⟩
  · simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
      (show Rep (raw i 0 0*z 0 + raw i 0 1*z 1) _ from (r.mul h).add ((color_rep i).mul g))
  · simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using
      (show Rep (raw i 1 0*z 0 + raw i 1 1*z 1) _ from ((back_rep i).mul h).add (r.neg.mul g))
  intro d
  rw [d,mul_zero,add_zero] at c
  exact (nonzero (by decide : (2:ZMod 5) ≠ 0) u) c

theorem start (i : Letter) : Tracked i (raw i *ᵥ home) := by
  have h : Rep (home 0) 1 := by simpa [home] using integer 1
  have g : Rep (home 1) 0 := by simpa [home] using integer 0
  exact pass i h g (by simp;decide)

theorem change {z : Qubit} (r : Tracked j z) (b : i ≠ j) :
    Tracked i (raw i *ᵥ z) := by
  obtain ⟨u,v,h,g,c,a⟩ := r
  refine pass i h g (fun d => (nonzero (sub_ne_zero.mpr (different.ne b)) c) ?_)
  linear_combination d - a

def run : List Letter → Qubit
  | [] => home
  | i :: w => raw i *ᵥ run w

theorem tracked (r : Reduced (i :: l)) : Tracked i (run (i::l)) := by
  induction l generalizing i with
  | nil => exact start i
  | cons j l ih =>
    obtain ⟨b,h⟩ := List.isChain_cons_cons.mp r
    exact change (ih h) b

theorem lower (r : Reduced (i :: l)) : 1 ≤ Complex.normSq (run (i::l) 1) := by
  obtain ⟨_,_,_,h,g,_⟩ := tracked r
  exact h.bound g

end ClockNetwork.WalkProbe

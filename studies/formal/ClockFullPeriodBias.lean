import Formal.ClockFullPeriodClosing

/-!
The cycle detector has uniform excess success R^(d+1)/2 for this choice of phase. This is an achieved rate for the specified readout.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FullPeriod
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {f g : ℕ → X → ℂ} {U : Mat X} {v : X → ℂ}
variable {d n i j l m : ℕ} {z : ℂ}
variable {k : Fin (d+1)}

def signal (k : Fin (d+1)) (z : ℂ) := radius k z ^ (d+1)

theorem strength (w : 0 < mass k z) : 0 < signal k z := by
  unfold signal radius
  positivity

theorem loop (h : Minimum k z) (w : 0 < mass k z) (p : 2 ≤ d)
    (s : z^(d+1) = Complex.I) :
    loopValue (finRotate (d+1)) (sectionOf (orbit k z) (d+1)) =
      -Complex.I * (signal k z : ℂ) := by
  simp only [loopValue,sectionOf,link h w p,prod_const,card_univ,Fintype.card_fin]
  rw [head h w p,← map_pow,mul_pow,s,map_mul,Complex.conj_I,← Complex.ofReal_pow,
    Complex.conj_ofReal,signal]

theorem readout (h : Minimum k z) (w : 0 < mass k z) (p : 2 ≤ d)
    (s : z^(d+1) = Complex.I) :
    ∃ M, Fits M ∧ ∀ U, BasisChange U →
      RayFrame.chance M (sectionOf (orbit k z) (d+1)) (sectionOf (reverse k z) (d+1)) U =
        1/2 + signal k z / 2 := by
  have m := strength w
  have e := loop h w p s
  have b := RayFrame.reflected (f:=sectionOf (orbit k z) (d+1))
    (g:=sectionOf (reverse k z) (d+1)) (fun i j => reflected h w _ _) (finRotate (d+1))
  rw [e,map_mul,map_neg,Complex.conj_I,neg_neg,Complex.conj_ofReal] at b
  have r : loopValue (finRotate (d+1)) (sectionOf (orbit k z) (d+1)) ≠
      loopValue (finRotate (d+1)) (sectionOf (reverse k z) (d+1)) := by
    rw [e,b]
    intro r
    have a := congrArg Complex.im r
    simp at a
    linarith
  obtain ⟨M,u,q⟩ := RayFrame.advantage (cut (source h w) _) (cut (back h w) _) r
  refine ⟨M,u,fun U v => ?_⟩
  have t : -Complex.I * (signal k z : ℂ) - Complex.I * signal k z =
      -(2 * (Complex.I * signal k z)) := by ring
  rw [q U v,e,b,t,norm_neg,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos m,Complex.norm_ofNat]
  ring

end ClockNetwork.FullPeriod

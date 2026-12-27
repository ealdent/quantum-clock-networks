import Formal.ClockLampLimitValue

/-!
Fix the two states before selecting the phase schedule.
Their lamp responses at coordinate zero are exactly opposite.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum HiddenBit Arithmetic
open scoped ComplexConjugate
open Stationary Storage Selection
variable {X : Type} [Fintype X] {F K P : Operator X} {e : ℝ}
variable (D : HiddenBit.Block F K P e) (B : Bands K levels) (s : SymmetricOp K)
variable {α β : ℂ} (o : Setting α β)

include o
theorem dark : P (Density.desired D α β) = 0 := by
  have y : P D.bright = D.bright := D.yes
  have g : P (D.other α β) = 0 := by
    rw [Block.other,turn,turn,map_add,map_add,map_smul,map_smul,D.response_at,
      D.response_at,y,smul_smul,smul_smul]
    have m := congrArg (fun z : ℂ => z • D.bright) o.close
    simpa only [add_smul,one_smul,zero_smul] using m
  rw [Density.desired,map_smul,g,smul_zero]

def twins (f : SymmetricOp F) (s : SymmetricOp K) (o : Setting α β) :
    HiddenBit.Twins F K P e := by
  have d := (D.same_k s o.first o.second).scale (Challenge.amplitude D.bright)
  refine ⟨Density.startWord D,Density.desired D α β,Density.start_weight D,
    d.norm.symm.trans (Density.start_weight D),Density.energy D,?_,Density.on D,dark D o,d,?_⟩
  · rw [Density.desired,Eigen,map_smul,D.other_free,smul_comm]
  exact fun c j => (D.same_full f s j o.first o.second).scale _

include D B s in
theorem target (p : Sharp P) (f : SymmetricOp F) (a b : ℝ) :
    Complex.normSq (pulse (amplitudes 1 1) (LampLimit.dial five a 0)) = 1 ∧
      Complex.normSq (pulse (amplitudes α β) (LampLimit.dial five a 0)) = 0 := by
  rw [← probability D B s p 1 1 a b,← probability D B s p α β a b,
    Stationary.start,Stationary.start,Density.aligned]
  exact ⟨(twins D f s o).on,(twins D f s o).off⟩

end ClockNetwork.LampLimit

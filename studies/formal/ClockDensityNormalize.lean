import Formal.ClockDensityGap

/-!
Normalize the bright state once. The choice of target phases is
independent of the actual starting state.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Storage Spectrum HiddenBit Stationary Selection
variable {X : Type} [Fintype X]
variable {F K P : Operator X} {e a b t : ℝ}
variable (D : HiddenBit.Block F K P e) (B : Bands K levels) (s : SymmetricOp K)

def startWord := Challenge.unit D.bright
def desired (α β : ℂ) := Challenge.amplitude D.bright • D.other α β

theorem start_weight : weight (startWord D) = 1 :=
  Challenge.unit_weight _ (lt_of_le_of_ne (weight_nn _)
    (Ne.symm (mt (weight_zero _).mp D.one)))

theorem energy : Eigen F e (startWord D) := D.at_free _ _

theorem on : P (startWord D) = startWord D := by
  rw [startWord,Challenge.unit,map_smul]
  exact congrArg (Challenge.amplitude D.bright • ·) D.yes

theorem aligned : desired D 1 1 = startWord D := by
  simp [desired,startWord,Challenge.unit,HiddenBit.Block.other,turn]

theorem dark : ∃ α β : ℂ, Complex.normSq α = 1 ∧ Complex.normSq β = 1 ∧
    P (desired D α β) = 0 := by
  obtain ⟨α,β,h,k,r⟩ := D.off
  exact ⟨α,β,h,k,by rw [desired,map_smul,r,smul_zero]⟩

include s

theorem points (α β : ℂ) (i : Fin 28) :
    B.part i (desired D α β) = mask α β i • B.part i (startWord D) := by
  rw [desired,startWord,Challenge.unit,map_smul,map_smul,other D B s,smul_comm]

theorem present (i : Fin 28) (h : B.part i (startWord D) ≠ 0) :
    i = 24 ∨ ∃ j, i = index j := by
  refine support D B s i fun v => h ?_
  rw [startWord,Challenge.unit,map_smul,v,smul_zero]

end ClockNetwork.Density

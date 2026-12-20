import Formal.ClockBlindFrameBalance

/-!
Choose an explicit basis with the time-odd Bloch component on the diagonal. Its common phase keeps all matrix entries rational over the Gaussian rationals.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Actions Fixed mixes)
open CycleProbe (changeBasis)
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real
variable {I X : Type} [Fintype I] [Fintype X]
variable {U V W : Mat X} {L : X → ℝ} {A B : Mat (I → X)} {M : Operator (I → Lab)}
variable {p t a : ℝ} {d : I → ℝ}
local instance (priority := 2000) : DecidableEq (I → X) := fun x y => Classical.propDecidable (x=y)
variable {Y : Mat Lab} {R D : Mat (I → Lab)}
open OddFlip (weights binary)
open ToneRead (spin)
open PortPoly (amplitude)
open OddProbe (slots)
variable {i j : Fin 2} {s : Fin 3}

def axis : Mat (Fin 2) :=
  !![(1+Complex.I)/2, (-1+Complex.I)/2; (1+Complex.I)/2, (1-Complex.I)/2]

def frame := FrameShell.extension (UnitaryClock.embed clock) axis

theorem unit : BasisChange axis := by
  rw [BasisChange]
  ext i j
  all_goals
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [axis,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
        Matrix.one_apply,map_ofNat,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem allowed : Allowed (total clock) frame :=
  ⟨FrameShell.extended (UnitaryClock.encoded _) unit, FrameShell.law (UnitaryClock.shell _) _⟩

def raw (p t : ℝ) : Mat (Fin 2) :=
  !![1-p, (amplitude p:ℂ)*conj (spin t); (amplitude p:ℂ)*spin t, p]

theorem logical (h : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    UnitaryClock.source clock (ray (qubit p)) t =
      FrameShell.send (UnitaryClock.embed clock) (raw p t) := by
  have k : spin 0 = 1 := by simp [spin,rotation]
  have v : UnitaryClock.source clock (ray (qubit p)) t = PortPoly.sample t p true := by
    simp [PortPoly.sample,PortPoly.origin]
  rw [v]
  ext i j
  all_goals
    rw [PortPoly.local_entry,PortPoly.image]
    have u : PortPoly.cell p t true i.1 j.1 = raw p t i.1 j.1 := by
      rw [PortPoly.explicit _ h]
      generalize i.1 = a
      generalize j.1 = b
      fin_cases a <;> fin_cases b <;>
        simp [raw,PortPoly.diag,PortPoly.fringe,PortPoly.atSign,weights,binary,k]
    rw [u]

end ClockNetwork.BlindFrame

import Formal.ClockBlindFrameBasis

/-!
In the rotated basis the sine occurs only on the diagonal. The two coherence amplitudes are complex conjugates and depend only on the cosine.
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

def oddPart (p t : ℝ) := 2 * amplitude p * Real.sin t
def plane (p c : ℝ) : ℂ := ↑(1-2*p:ℝ) + ↑(2*amplitude p*c:ℝ)*Complex.I

def rotated (p t : ℝ) : Mat (Fin 2) :=
  !![(1-(oddPart p t:ℂ))/2, plane p (Real.cos t)/2;
     conj (plane p (Real.cos t))/2, (1+(oddPart p t:ℂ))/2]

set_option maxHeartbeats 1200000 in
theorem turn_axis (p t : ℝ) : changeBasis axis (raw p t) = rotated p t := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [changeBasis,axis,raw,rotated,oddPart,plane,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.conjTranspose_apply,map_ofNat,Complex.div_re,Complex.div_im,Complex.normSq_apply,
      (ToneRead.components t).1,(ToneRead.components t).2,-Complex.ofReal_sin,-Complex.ofReal_cos] <;> ring

theorem viewed (h : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) (x y : Lab) :
    changeBasis frame (UnitaryClock.source clock (ray (qubit p)) t) x y =
    if x.1 = x.2 ∧ y.1 = y.2 then rotated p t x.1 y.1 else 0 := by
  rw [logical h,frame,FrameShell.on_image (UnitaryClock.encoded _),turn_axis,PortPoly.image]

end ClockNetwork.BlindFrame

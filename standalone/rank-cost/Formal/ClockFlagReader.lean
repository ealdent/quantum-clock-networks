import Formal.ClockFlagCoefficients

/-!
The d rotated vectors give a complete device measurement
by uniform assignment on their orthogonal complement. Its
diagonal signal is the mean Fourier length.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {d : ℕ} [NeZero d]

open scoped ComplexConjugate

variable (η : ℝ)
theorem orthogonal (i j : ZMod d) :
    dot (rotated η i) (rotated η j) = if i=j then 1 else 0 := by
  rw [rotated,rotated,packet_dot,Complex.conj_ofReal,overlap]
  have h := congrArg Complex.ofReal (balance d η)
  push_cast at h
  linear_combination h

theorem correct (i : ZMod d) :
    dot (rotated η i) (tag η i) = (meanLength d η:ℂ) := by
  rw [rotated,tag,packet_dot,Complex.conj_ofReal,sharp,Selection.dot_sub_l,
    ← dual (Meter.ket i) (constant (cut d η)),basis_dot,basis_dot,constant,Complex.conj_ofReal,
    Meter.ket,if_pos rfl]
  have h := congrArg Complex.ofReal (align d η)
  push_cast at h
  linear_combination h

def axes (d : ℕ) [NeZero d] (η : ℝ) : Family (ZMod d) (Window d) :=
  ⟨rotated η,orthogonal η⟩
def reader (d : ℕ) [NeZero d] (η : ℝ) := (axes d η).detector

theorem achieved_tag (i : ZMod d) :
    meanLength d η ^ 2 ≤ expect (reader d η) i (tag η i) := by
  let F := axes d η
  let u := tag η i
  have g : dot (F.vec i) u = (meanLength d η:ℂ) := correct η i
  have r : dot u (F.vec i) = (meanLength d η:ℂ) := by
    rw [← dual,g,Complex.conj_ofReal]
  change _ ≤ (F.element i u u).re
  rw [Family.element,g,r,dot_self,dot_self,← Complex.ofReal_sub,← Complex.ofReal_natCast,
    ← Complex.ofReal_div,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re,← sq]
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (F.bessel u)) (by positivity))

end ClockNetwork.Flag

import Formal.ClockApparatusLocal

/-!
The two binary modes and the d guess directions have
parallel components on the idle side. Their common size
determines how strongly the conservation bound applies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

open Flag Selection
open scoped ComplexConjugate
variable (η : ℝ) (i j : ZMod d)

omit [NeZero d] in
theorem idle_plus :
    idlePart (plusMode η i j) = ((η / factor η:ℝ):ℂ) • Meter.ket (0:ZMod d) := by
  funext x
  simp only [idlePart,plusMode,combine,tag,packet,positivePart,negativePart,Pi.smul_apply,
    smul_eq_mul,Bool.false_eq_true,if_false]
  push_cast
  ring

omit [NeZero d] in
theorem idle_rotated :
    idlePart (rotated η i) = ((tilt d η:ℝ):ℂ) • Meter.ket (0:ZMod d) := by
  rfl

theorem idle_overlap (z : ℝ) :
    (dot ((z:ℂ) • Meter.ket (0:ZMod d)) ((z:ℂ) • Meter.ket (0:ZMod d))).re = z^2 := by
  rw [dot_scale_l,dot_scale_r,Complex.conj_ofReal,basis_dot]
  simp [Meter.ket,sq]

theorem link_modes : (link (plusMode η i j) (minusMode η i j)).re ^ 2 = (η/factor η)^4 := by
  rw [link,Flag.reverse,idle_plus,idle_plus,idle_overlap]
  ring

theorem link_axes : (link (rotated η i) (rotated η j)).re ^ 2 = tilt d η^4 := by
  rw [link,idle_rotated,idle_rotated,idle_overlap]
  ring

end ClockNetwork.Apparatus

import Formal.ClockApparatusEffect

/-!
A finite conservation-law inequality for testing two states.
An invariant detector cannot report opposite deterministic
outcomes across a nonzero Hamiltonian matrix element.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

open Witness Selection

variable (H : Operator X) (e : ℝ) (u v : X → ℂ)
variable {M : Operator X} (f : Effect M) (g : SymmetricOp H)
variable (c : Commute H M)
include f g c

theorem cancel :
    dot u (miss H e v) =
      dot (u-M u) (miss H e v) + dot (miss H e u) (M v) := by
  rw [dot_sub_l,Witness.miss,dot_sub_r,dot_sub_r,Witness.miss,dot_sub_l,dot_scale_l,dot_scale_r,
    dot_scale_r,Complex.conj_ofReal,← f.herm,← f.herm,← g,Offset.commute_apply _ _ c]
  ring

theorem limitation {T : ℝ} (a : Witness.error H e u ≤ T) (b : Witness.error H e v ≤ T) :
    (dot u (miss H e v)).re ^ 2 ≤
      2*T*(weight u - mean M u + mean M v) := by
  have l := re_sq (u-M u) (miss H e v)
  have r := re_sq (miss H e u) (M v)
  have t : 0 ≤ T := (error_nn H e u).trans a
  have p := l.trans (mul_le_mul (no f u) b (weight_nn _) ((weight_nn _).trans (no f u)))
  have q := r.trans (mul_le_mul a (yes f v) (weight_nn _) t)
  rw [Apparatus.cancel H e u v f g c,Complex.add_re]
  linarith only [p,q,sq_nonneg ((dot (u-M u) (miss H e v)).re - (dot (miss H e u) (M v)).re)]

end ClockNetwork.Apparatus

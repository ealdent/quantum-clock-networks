import Formal.ClockApparatusCompression

/-!
The real matrix elements of the effective commutator
are bounded by the reference standard deviation. Center
each effect at one half before using Cauchy-Schwarz.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

open Selection Witness
variable (r : Reference Y) (H M : Operator X)
def bracket (u v : X → ℂ) :=
  (dot (H u) (M v)).re - (dot (M u) (H v)).re

theorem conserved (s : SymmetricOp H) (t : SymmetricOp M) (h : Commute H M)
    (u v : X → ℂ) : bracket H M u v = 0 := by
  rw [bracket,← s,← t,Offset.commute_apply _ _ h,sub_self]

theorem centered_orthogonal (T : Operator (X × Y)) (u v : X → ℂ) :
    (dot (product u (miss r.law r.center r.state))
      (Offset.shift T 1 (1*1/2) (product v r.state))).re =
    (dot (product u (miss r.law r.center r.state)) (T (product v r.state))).re := by
  rw [Offset.shift,LinearMap.sub_apply,LinearMap.smul_apply,Complex.ofReal_one,one_smul,
    LinearMap.smul_apply,LinearMap.id_apply,dot_sub_r,dot_scale_r,dot_product,
    ← dual r.state _,r.centered,map_zero,mul_zero,mul_zero,sub_zero]

theorem half_bound (T : Operator (X × Y)) (f : Effect T) (u v : X → ℂ) :
    (dot (product u (miss r.law r.center r.state)) (T (product v r.state))).re ^ 2 ≤
      r.variance * weight u * weight v / 4 := by
  rw [← centered_orthogonal]
  have h := Offset.half T (a:=1) f.herm one_pos f.lower
    (fun w => by rw [one_mul];exact f.upper w) (product v r.state)
  refine le_trans ((re_sq ..).trans (mul_le_mul_of_nonneg_left h (weight_nn _))) ?_
  rw [mass_product,mass_product,r.normalized,Reference.variance,Witness.error]
  exact le_of_eq (by ring)

end ClockNetwork.Apparatus

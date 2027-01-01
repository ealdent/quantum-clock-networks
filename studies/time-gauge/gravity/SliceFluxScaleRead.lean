import SliceFluxScaleChange

/-! # Separate the reciprocal scale and its first conformal derivative -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open Tidal.Fock (Space)
variable {U : R} {x y : Space} {W D E Z : R}

theorem once_identifies (h : Spacelike T) {k : Spacelike U} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (he : ∀ u f, once k x T W u f = once k y T Z u f) :
    W = Z := by
  apply ray_injective h
  intro u f
  rw [← once_eq h k hx,← once_eq h k hy Z,he]

theorem twice_difference (h : Spacelike T) (k : Spacelike U)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (W D E : R) (u : Bool) (f : R) :
    twice k x T W D u f - twice k y T W E u f =
      ray T ((D-E) * b T W 1) u f := by
  rw [twice,twice,orderPort_eq h k hx,orderPort_eq h k hy,← map_sub,successive_change h]
  rfl

theorem twice_identifies (h : Spacelike T) {k : Spacelike U}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ∀ z, 0 < eval z W)
    (he : ∀ u f, twice k x T W D u f = twice k y T W E u f) :
    D = E := by
  have hz : (D-E) * b T W 1 = 0 := by
    apply ray_injective h
    intro u f
    rw [ray_zero h,← twice_difference h k hx hy W D E,he,sub_self]
  apply eval_ext
  intro z
  have ha := congrArg (eval z) hz
  rw [b,verticalFactor,mul_one,map_mul,map_sub,map_mul,map_zero] at ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right (mul_pos (hw z) (root_pos h z)).ne')
#print axioms once_identifies
#print axioms twice_difference
#print axioms twice_identifies

end ADM.Slice.GraphFlux.ProperNormal

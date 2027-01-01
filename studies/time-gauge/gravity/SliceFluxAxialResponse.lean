import SliceFluxAxial

/-! # Determine a smooth normal multiplier with two quadratures -/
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
open Tidal.Fock (Space ground)

def ray (T W : R) (u : Bool) (f : R) :=
  coefficientPort (axial,u) (motion T (b T W 1) (v T W 1) (carrier axial f) ground)

theorem ray_eq (h : Spacelike T) (W : R) (u : Bool) (f : R) :
    ray T W u f = 4 * avg ((W * invRoot T * (normal T 0-1)) *
      S T (freq axial.val.1) axial.val.1 (offset u) * f) := by
  rw [ray,motion,coefficientPort_sample h]
  change avg (dot _ (datum T axial (offset u))) = _
  rw [motion_pair h,axial_slip h,carrier,dot_plane,mul_smul_comm,map_smul,smul_eq_mul,
    mul_assoc (W * invRoot T * _) _ f,mul_comm (S _ _ _ _)]

theorem ray_zero (h : Spacelike T) (u : Bool) (f : R) : ray T 0 u f = 0 := by
  simp [ray_eq h]

theorem ray_injective (h : Spacelike T) {W D : R}
    (he : ∀ u f, ray T W u f = ray T D u f) : W = D := by
  let A := W * invRoot T * (normal T 0-1)
  let B := D * invRoot T * (normal T 0-1)
  let P := fun u => S T (freq axial.val.1) axial.val.1 (offset u)
  have hz (u : Bool) : (A-B)*P u=0 := by
    apply scalar_separate
    intro f
    have hs := he u f
    rw [ray_eq h,ray_eq h] at hs
    rw [sub_mul,sub_mul,map_sub,sub_eq_zero]
    exact mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) hs
  have hp : P false ^ 2 + P true ^ 2 = 1 := two_phases T axial
  have hab : A = B := by
    apply sub_eq_zero.mp
    calc
      A-B = (A-B) * (P false^2+P true^2) := by rw [hp,mul_one]
      _ = 0 := by rw [mul_add,sq,sq,← mul_assoc,← mul_assoc,hz,hz]; simp
  apply axial_cancel h
  rw [axial_slip h,axial_slip h]
  exact hab
#print axioms ray_eq
#print axioms ray_zero
#print axioms ray_injective

end ADM.Slice.GraphFlux.ProperNormal

import SliceFluxAxialResponse

/-! # The symmetric part retains the change of scale erased by the bracket -/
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
variable {U : R} {x : Space}

def once (k : Spacelike U) (x : Space) (T W : R) (u : Bool) (f : R) : ℝ :=
  let F := carrier axial f
  deriv (fun s : ℝ => reading k x (axial,u) (T+s • b T W 1)
    (F+s • drag (v T W 1) F)) 0

def twice (k : Spacelike U) (x : Space) (T W D : R) (u : Bool) (f : R) : ℝ :=
  orderPort k x (axial,u) T W D 1 1 (carrier axial f)

theorem once_eq (h : Spacelike T) (k : Spacelike U) (hx : ‖x‖ = 1)
    (W : R) (u : Bool) (f : R) :
    once k x T W u f = ray T W u f :=
  (affine_read h k hx (axial,u) (b T W 1) (carrier axial f)
    (drag (v T W 1) (carrier axial f))).deriv

theorem b_difference (T W D E : R) :
    nextB T W D 1 1 0 - nextB T W E 1 1 0 =
      b T ((D-E) * b T W 1) 1 := by
  simp only [nextB,db,dVertical,b,verticalFactor]
  ring

theorem v_difference (T W D E : R) :
    nextV T W D 1 1 0 0 - nextV T W E 1 1 0 0 +
      flowBracket (velocity T W 1 0) (velocity T W 1 0) =
      v T ((D-E) * b T W 1) 1 := by
  funext i
  simp only [nextV,dv,dTemporal,Pi.add_apply,Pi.sub_apply,flowBracket,sub_self,add_zero,
    v,temporal]
  ring

theorem successive_change (h : Spacelike T) (W D E : R) (F : Data) :
    successive T W D 1 1 0 0 F ground - successive T W E 1 1 0 0 F ground =
      motion T (b T ((D-E) * b T W 1) 1) (v T ((D-E) * b T W 1) 1) F ground := by
  rw [successive,successive,ordered_sub h,b_difference,v_difference]
#print axioms once_eq
#print axioms b_difference
#print axioms v_difference
#print axioms successive_change

end ADM.Slice.GraphFlux.ProperNormal

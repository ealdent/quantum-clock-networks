import SliceFluxDirection

/-! # All four embedding velocities are distinguished by the radiation vacuum -/
noncomputable section
namespace ADM.Slice.GraphFlux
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
open Tidal.Fock (ground)
open ProperNormal (adv)
variable {X Y : Vec R} {M N : R}

theorem slip_revAxis (T M : R) (X : Vec R) (i : I) :
    slip T M X (-(basisVector i)) = -X i - freq (basisVector i) • (M + adv X T) := by
  rw [slip_neg]
  simp [basisVector,ite_smul]

theorem motion_injective (h : Spacelike T)
    (he : ∀ F, motion T M X F ground = motion T N Y F ground) :
    M = N ∧ X = Y := by
  have hs (i : I) := slip_eq h he (axis_ne i)
  have hr (i : I) := slip_eq h he (neg_ne_zero.mpr (axis_ne i))
  simp only [slip_axis] at hs
  simp only [slip_revAxis] at hr
  have hv : X = Y := by
    funext i
    apply eval_ext
    intro x
    have a := congrArg (eval x) (hs i)
    have b := congrArg (eval x) (hr i)
    simp only [map_sub,map_neg] at a b
    linarith
  subst Y
  refine ⟨?_,rfl⟩
  apply eval_ext
  intro x
  have e := congrArg (eval x) (hs 0)
  simp only [map_sub,map_smul,smul_eq_mul,map_add] at e
  exact add_right_cancel (mul_left_cancel₀ (freq_pos (axis_ne 0)).ne' (sub_right_injective e))
#print axioms slip_revAxis
#print axioms motion_injective

end ADM.Slice.GraphFlux

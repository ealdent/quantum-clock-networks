import TorusQuadraticActionTransfer
import TorusQuadraticActionOutside

/-! # Exact finite-site canonical dynamics on the total-number domain -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open Pair (waveDen waveNum gain)

open Action (alpha beta transferA transferB)

/-- Two arbitrary endpoints for a lowering operator on an active mode. -/
theorem propagate_annihilate_between (s : ℝ) (hc : c ≠ 0) (hi : i ∈ A)
    (b : Bool) (r t : ℝ) (hx : regular x) :
    fullAnnihilate (.inr (i,b)) (propagate s c A r t x) =
      propagate s c A r t (transferA (gain s c i) r t • fullAnnihilate (.inr (i,b)) x +
        transferB (gain s c i) r t • fullCreate (.inr (i,!b)) x) := by
  obtain ⟨y,hy,rfl⟩ : ∃ y, regular y ∧ x = propagate s c A 0 r y := by
    exact ⟨_,propagate_preserves_regular s c A r 0 hx,
      (propagate_comp s c A r 0 r x).trans (propagate_self s c A r x) |>.symm⟩
  rw [propagate_comp,propagate_annihilate s hc hi b t hy,propagate_annihilate s hc hi b r hy,
    propagate_create s hc hi (!b) r hy,Bool.not_not,← map_smul,← map_smul,← map_add,propagate_comp]
  apply congrArg (propagate s c A 0 t)
  simpa only [alpha,beta,map_div₀,map_ofNat,starRingEnd_self_apply] using
    (Action.recombine (gain s c i) r t (fullAnnihilate (.inr (i,b)) y)
      (fullCreate (.inr (i,!b)) y)).symm

/-- The adjoint row on the same number domain. -/
theorem propagate_create_between (s : ℝ) (hc : c ≠ 0) (hi : i ∈ A)
    (b : Bool) (r t : ℝ) (hx : regular x) :
    fullCreate (.inr (i,b)) (propagate s c A r t x) =
      propagate s c A r t (conj (transferA (gain s c i) r t) • fullCreate (.inr (i,b)) x +
        conj (transferB (gain s c i) r t) • fullAnnihilate (.inr (i,!b)) x) := by
  refine Action.ext _ fun y hy => ?_
  rw [fullCreate_pair _ (propagate_preserves_regular _ _ _ _ _ hy)
    (propagate_preserves_regular _ _ _ _ _ hx),
    propagate_annihilate_between s hc hi b r t hy,LinearIsometryEquiv.inner_map_map,
    inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
    inner_smul_right,inner_smul_right,fullCreate_pair _ hx hy,fullCreate_pair _ hy hx]
  simp only [map_add,map_mul,starRingEnd_self_apply]

#print axioms propagate_annihilate_between
#print axioms propagate_create_between
#print axioms propagate_annihilate_outside
#print axioms propagate_create_outside
#print axioms propagate_preserves_regular

end ADM.Quantum.Osgood.Quadratic

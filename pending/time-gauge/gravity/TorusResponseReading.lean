import TorusResponseField

/-! # The shear measured on reconstructed ADM data -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Response
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open LatticeShear (Probe shear shear_probe bending unit_norm unit_planar)
open LatticeChart (unitCoord)
open LatticeLift

variable {S : Finset Site} {s c r : ℝ}

/-- Projection onto a homogeneous momentum coordinate. -/
def shearCoord (a : Hom) : Input S →L[ℝ] ℝ :=
  ∑ i, a i • (ContinuousLinearMap.proj i).comp ((homAngle S).comp (pAngle S))

theorem shearCoord_apply (a : Hom) (d : Input S) :
    shearCoord a d = ∑ i, a i * d.2.2.1 i := by
  rw [shearCoord,ContinuousLinearMap.sum_apply]
  rfl

theorem shearCoord_pair (a : Hom) (d : Input S) :
    shearCoord a d = coordPair d.2.2 (a,0) := by
  rw [shearCoord_apply,coordPair,LatticeChart.coordinate_sum]
  simp [mul_comm]

/-- The same shifted-momentum reading used for the ADM equations. -/
def shearReading (u : Chart S s c) (θ : Tensor R) (d : Input S) :=
  avg (pair θ ((u.W d).P - c • (volumeCovector (u.z d) 1).1))

theorem reading_eq (u : Chart S s c) {θ : Tensor R} (hθ : Probe θ) (d : Input S) :
    shearReading u θ d = Real.exp (-(2*d.1)) * shearCoord (project θ) d := by
  have e : (u.W d).P = c • (volumeCovector (u.z d) 1).1 + u.P d := rfl
  rw [shearReading,e,add_sub_cancel_left,u.probe_P d hθ,shearCoord_apply]

def flow (u : Chart S s c) := canonicalField (-4/c) u.H

def rate (u : Chart S s c) (θ : Tensor R) (d : Input S) :=
  Real.exp (-(2*d.1)) * (shearCoord (project θ) (flow u d) - 2 * shearCoord (project θ) d)

theorem reading_derivative (u : Chart S s c) {θ : Tensor R} (hθ : Probe θ)
    {γ : ℝ → Input S} (h : HasDerivAt γ (flow u (γ r)) r) :
    HasDerivAt (fun t => shearReading u θ (γ t)) (rate u θ (γ r)) r := by
  have h₁ : HasDerivAt (fun t => (γ t).1) 1 r :=
    (lengthAngle S).hasFDerivAt.comp_hasDerivAt r h
  have h₂ : HasDerivAt (fun t => shearCoord (project θ) (γ t))
      (shearCoord (project θ) (flow u (γ r))) r :=
    (shearCoord (project θ)).hasFDerivAt.comp_hasDerivAt r h
  simp_rw [reading_eq u hθ]
  convert (h₁.const_mul 2).neg.exp.mul h₂ using 1
  rw [rate,Pi.neg_apply]
  ring

theorem shear_limit (u : Chart S s c) (h : Inside s u.t ((r,0,0) : Input S))
    (a : Hom) (p : Coord S) :
    Tendsto (fun t : ℝ => shearCoord a (flow u (r,0,t • p)) / t^2)
      (𝓝[≠] 0) (𝓝 ((4/c) * Real.exp (-(3*r)) * avg (bending (uniform a) (field p)))) := by
  have he := (u.shear_gradient h a p).const_mul (4/c)
  rw [← mul_assoc] at he
  refine he.congr (fun t => ?_)
  rw [shearCoord_pair,flow,momentum_pair]
  ring

theorem shear_pressure (u : Chart S s c) (h : Inside s u.t ((r,0,0) : Input S))
    (i : ↥S) (b : Fin 2) :
    Tendsto (fun t : ℝ => shearCoord (project (shear i.val.1.val))
      (flow u (r,0,(0,t • unitCoord i b))) / t^2)
      (𝓝[≠] 0) (𝓝 ((8/c) * Real.exp (-(3*r)))) := by
  have he := shear_limit u h (project (shear i.val.1.val)) (0,unitCoord i b)
  rw [uniform_project (shear_probe (TensorForm.forward_ne i.val.1.property)),field_wave,
    (unit_planar i b).bending,two_mul,map_add,unit_norm] at he
  convert he using 1
  · funext t
    simp only [Prod.smul_mk,smul_zero]
  · congr 1
    ring

theorem reading_pressure (u : Chart S s c) (h : Inside s u.t ((r,0,0) : Input S))
    (i : ↥S) (b : Fin 2) :
    Tendsto (fun t : ℝ => rate u (shear i.val.1.val) (r,0,(0,t • unitCoord i b)) / t^2)
      (𝓝[≠] 0) (𝓝 ((8/c) * Real.exp (-(5*r)))) := by
  have he := (shear_pressure u h i b).const_mul (Real.exp (-(2*r)))
  rw [mul_left_comm,← Real.exp_add,show -(2*r) + -(3*r) = -(5*r) by ring] at he
  refine he.congr (fun t => ?_)
  have hz : shearCoord (project (shear i.val.1.val))
      (r,0,(0,t • unitCoord i b)) = 0 := by simp [shearCoord_apply]
  rw [rate,hz,mul_zero,sub_zero,mul_div_assoc]

#print axioms reading_derivative
#print axioms shear_limit
#print axioms shear_pressure
#print axioms reading_pressure
end ADM.Quantum.TorusModuli.Response

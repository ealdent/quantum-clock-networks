import TorusMovingFlowCost
import TorusMotionFlowJet

/-! # Exact spatial differential on the weak chart

For increments at fixed scale the moving reference is constant. This leaves a
difference of Hamiltonian derivatives and the ten finite shear derivatives.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E K : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : Input} {γ : ℝ → Input}


namespace Segment
variable (q : Segment u a T ε γ)
include q

theorem spatial_jet (w : Window u a) (hd : d ∈ domain s a) (hv : v.1 = 0) :
    energyJet (detector u T ε γ) (weaken d) v =
      exp (-d.1) * (fderiv ℝ u.H d v - fderiv ℝ u.H (extendPath T ε γ (d.1-s)) v) +
        ∑ j, gapRate d (extendPath T ε γ (d.1-s)) v 0 j := by
  let f := fun r : ℝ => d + r • v
  let z := extendPath T ε γ (d.1-s)
  have hf : HasDerivAt f v 0 := chart_direction d v
  have h₀ : f 0 = d := by simp [f]
  have h₁ (r : ℝ) : (f r).1 = d.1 := by simp [f,hv]
  have he := ((q.detector_smooth w (mem_compactSet hd)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (weaken.hasFDerivAt.comp_hasDerivAt 0 hf) (by simp [h₀])
  have hh := (u.analytic_H (w.inside d hd)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hf h₀.symm
  have ht := (fderiv ℝ u.H z).hasFDerivAt.comp_hasDerivAt 0 (hf.sub_const z)
  have hg := shear_deriv hf (hasDerivAt_const (0:ℝ) z)
  rw [h₀] at hg
  have hcost : HasDerivAt (detector u T ε γ ∘ (weaken ∘ f))
      (exp (-d.1) * (fderiv ℝ u.H d v - fderiv ℝ u.H z v) +
        ∑ j, gapRate d z v 0 j) 0 := by
    refine ((((hh.sub_const (u.H z)).sub ht).const_mul (exp (-d.1))).add hg).congr_of_eventuallyEq ?_
    refine Eventually.of_forall fun r => ?_
    simp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply,q.detector_eval,h₁,gap,z]
  exact he.unique hcost

theorem wave_jet (w : Window u a) (hd : d ∈ domain s a) (hv : low v = 0) :
    energyJet (detector u T ε γ) (weaken d) v =
      exp (-d.1) * (fderiv ℝ u.H d v - fderiv ℝ u.H (extendPath T ε γ (d.1-s)) v) := by
  have ht : v.1 = 0 := congrArg Prod.fst hv
  have hx : v.2.1.1 = 0 := congrArg (fun y : Input => y.2.1.1) hv
  have hp : v.2.2.1 = 0 := congrArg (fun y : Input => y.2.2.1) hv
  rw [q.spatial_jet w hd ht]
  simp [gapRate,qGap,pGap,hx,hp]

theorem wave_jet_at (w : Window u a) (hd : d ∈ domain s a)
    (ht : |t| ≤ T) (hs : d.1 = s+t) (hv : low v = 0) :
    energyJet (detector u T ε γ) (weaken d) v =
      exp (-d.1) * (fderiv ℝ u.H d v - fderiv ℝ u.H (γ t) v) := by
  rw [q.wave_jet w hd hv,hs,add_sub_cancel_left,(q.agrees ht).eq_of_nhds]

theorem spatial_jet_at (w : Window u a) (hd : d ∈ domain s a)
    (ht : |t| ≤ T) (hs : d.1 = s+t) (hv : v.1 = 0) :
    energyJet (detector u T ε γ) (weaken d) v =
      exp (-d.1) * (fderiv ℝ u.H d v - fderiv ℝ u.H (γ t) v) +
        ∑ j, gapRate d (γ t) v 0 j := by
  rw [q.spatial_jet w hd hv,hs,add_sub_cancel_left,(q.agrees ht).eq_of_nhds]

#print axioms spatial_jet
#print axioms wave_jet_at
#print axioms spatial_jet_at

end Segment
end ADM.Quantum.Motion.Moving

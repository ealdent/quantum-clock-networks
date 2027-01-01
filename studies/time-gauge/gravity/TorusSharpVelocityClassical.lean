import TorusSharpVelocityBase

/-! # Exact shear velocities of a smooth moving Einstein segment -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff
open TorusAtlas (Atlas Coord weaken shearUnit)
open TorusAtlas.Clip (Window Labels)
open Osgood (Detector TimeContinuous UniformZero Propagates clockK unitFrame packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open AntiWick.Infinite (neutral)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000

variable {a c s T ε t : ℝ} {u : Atlas s c} {γ : ℝ → Input}

open TorusAtlas (xIn pIn hIn)
open TorusAtlas.Clip (data time_eq)
open Osgood (shearX shearP shearDirection displace displace_label displace_open)
open AntiWick.Infinite.Packet.Chart (rawQ_canonical rawP_canonical)
variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (i : Fin 5)

/-- On the inner quarter, the clip leaves a full germ of each shear line unchanged. -/
theorem velocity_response (q : Segment u a T ε γ) (ht : |t| ≤ T) (v : ℂ) :
    Clock.response β ρ w i v t (label β ρ γ t) =
      (-4/c) * fderiv ℝ u.H (γ t) (shearDirection ρ i v) := by
  have hx : ‖(γ t).2.1‖ ≤ a/4 := (norm_fst_le _).trans (q.small _ ht)
  have hp : ‖(γ t).2.2‖ ≤ a/4 := (norm_snd_le _).trans (q.small _ ht)
  let d := shearDirection ρ i v
  have h : HasDerivAt (fun l : ℝ => γ t + l • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add (γ t)
  have hh : HasFDerivAt u.H (fderiv ℝ u.H (γ t)) (γ t + (0:ℝ) • d) := by
    rw [zero_smul,add_zero]
    exact (u.analytic_H (q.solution _ (q.in_time ht)).1).differentiableAt.hasFDerivAt
  apply (Clock.response_deriv β ρ w i v t (label β ρ γ t)).unique
  refine ((hh.comp_hasDerivAt (0:ℝ) h).const_mul (-4/c)).congr_of_eventuallyEq ?_
  filter_upwards [displace_open w.pos hx i (shearX ρ v),displace_open w.pos hp i (shearP ρ v)]
    with l hq hp'
  rw [label,mode,Clock.point,displace_label,
    time_eq (show |s+t-s| ≤ a by simpa using ht.trans q.interval)]
  rw [data,rawQ_canonical,rawP_canonical,hq,hp']
  change _ = (-4/c) * u.H (((γ t).1,(γ t).2.1,(γ t).2.2) + l • d)
  simp only [d,shearDirection,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,displace,q.scale_at ht]

theorem velocityQ_at (q : Segment u a T ε γ) (ht : |t| ≤ T) :
    (velocityQ β ρ w i t).value (label β ρ γ t) = u.velocity (γ t) (shearUnit i) := by
  have h : shearDirection ρ i Complex.I =
      (Real.sqrt 2 * ρ.val) • ((0,0,shearUnit i) : TorusAtlas.State) := by
    simp [shearDirection,shearX,shearP]
  rw [velocityQ_value,velocity_response β ρ w i q ht,h,map_smul,smul_eq_mul,TorusAtlas.Atlas.velocity]
  have hρ := ρ.property
  have h₂ : 0 < Real.sqrt 2 := by positivity
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem velocityP_at (q : Segment u a T ε γ) (ht : |t| ≤ T) :
    (velocityP β ρ w i t).value (label β ρ γ t) = u.force (γ t) (shearUnit i) := by
  have h : shearDirection ρ i 1 =
      (Real.sqrt 2 / ρ.val) • ((0,shearUnit i,0) : TorusAtlas.State) := by
    simp [shearDirection,shearX,shearP]
  rw [velocityP_value,velocity_response β ρ w i q ht,h,map_smul,smul_eq_mul,TorusAtlas.Atlas.force]
  have hρ := ρ.property
  have h₂ : 0 < Real.sqrt 2 := by positivity
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem velocityQ_deriv (q : Segment u a T ε γ) (ht : |t| ≤ T) :
    HasDerivAt (fun r => (γ r).2.1.1 i) ((velocityQ β ρ w i t).value (label β ρ γ t)) t := by
  obtain ⟨_,v,hv,hr⟩ := q.solution t (q.in_time ht)
  rw [velocityQ_at β ρ w i q ht,← (hr.shear i).1]
  let read : TorusAtlas.State →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (hIn.comp xIn)
  exact read.hasFDerivAt.comp_hasDerivAt t hv

theorem velocityP_deriv (q : Segment u a T ε γ) (ht : |t| ≤ T) :
    HasDerivAt (fun r => (γ r).2.2.1 i) ((velocityP β ρ w i t).value (label β ρ γ t)) t := by
  obtain ⟨_,v,hv,hr⟩ := q.solution t (q.in_time ht)
  rw [velocityP_at β ρ w i q ht,← (hr.shear i).2]
  let read : TorusAtlas.State →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (hIn.comp pIn)
  exact read.hasFDerivAt.comp_hasDerivAt t hv

#print axioms velocity_response
#print axioms velocityQ_deriv
#print axioms velocityP_deriv

end ADM.Quantum.Sharp.Free

import TorusMovingFlowCost
import TorusOrbitBoundStrong

/-! # Moving both endpoints at fixed displacement -/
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

open TorusAtlas (frame frame_read)
open TorusAtlas.Project (readout readout_eq)

private theorem tangent_of_rate (hr : TorusAtlas.Homogeneous.Rate u z v) :
    TangentChart u z v.2.1 v.2.2 := by
  have e (b : Coord) (i : TensorForm.Index) :
      readout (frame b) i = LatticeAtlas.coefficient b.2 i := by
    rw [readout_eq,TensorForm.amplitude,frame_read]
  exact ⟨fun g => (hr.shear g).1,fun g => (hr.shear g).2,
    fun i => (e _ i).symm.trans (hr.position.2 i),
    fun i => (e _ i).symm.trans (hr.momentum.2 i)⟩

private theorem shifted (t : ℝ) : Tendsto (fun h => t+h) (𝓝 0) (𝓝 t) := by
  simpa only [add_zero] using (continuous_const.add continuous_id : Continuous
    (fun h : ℝ => t+h)).tendsto 0


namespace Segment
variable (q : Segment u a T ε γ)
include q

/-- The statement includes both endpoints of the observation interval. The
derivative uses the uncut reference in a full neighborhood of each time. -/
theorem along (w : Window u a) (hd : d ∈ domain s a) (ht : |t| ≤ T) (hs : d.1 = s+t) :
    HasDerivAt (fun h => energy u (d + (γ (t+h) - γ t)) (γ (t+h)))
      (partialTime (detector u T ε γ) (weaken d) +
        plainDar (energyJet (detector u T ε γ) (weaken d)) (clockJet u (γ t))) 0 := by
  obtain ⟨_,v,hv,hr⟩ := q.solution t (q.in_time ht)
  let f := fun h : ℝ => d + (γ (t+h) - γ t)
  have hf : HasDerivAt f v 0 := by
    have hg := hv.scomp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add t) (by simp)
    rw [one_smul] at hg
    exact (hg.sub_const (γ t)).const_add d
  have he := (q.detector_smooth w (mem_compactSet hd)).differentiableAt (by norm_num)
  have h₀ : f 0 = d := by simp [f]
  have hj := he.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (weaken.hasFDerivAt.comp_hasDerivAt 0 hf) (by simp [h₀])
  have hb : weaken v = unitTime + weaken (0,v.2.1,v.2.2) := by
    have hu : weaken (1,0,0) = unitTime := by
      change ((1:ℝ),TorusAtlas.weakCoord 0,TorusAtlas.weakCoord 0) = _
      rw [map_zero]
      rfl
    rw [← hu,← map_add]
    congr 1
    exact Prod.ext (by simp [hr.scale]) (by change v.2 = 0 + v.2; rw [zero_add])
  rw [hb,map_add] at hj
  rw [energyJet,(tangent_of_rate hr).action,partialTime]
  refine hj.congr_of_eventuallyEq ?_
  filter_upwards [(shifted t).eventually (q.agrees ht),
    (shifted t).eventually (isOpen_Ioo.eventually_mem (q.in_time ht))] with h hag hi
  have h₁ : (f h).1 = s+(t+h) := by
    rw [show (f h).1 = d.1 + ((γ (t+h)).1 - (γ t).1) from rfl,hs,
      q.scale _ hi,q.scale_at ht]
    ring
  change energy u (f h) (γ (t+h)) = detector u T ε γ (weaken (f h))
  rw [q.detector_eval,energy,h₁,add_sub_cancel_left,hag,q.scale _ hi]

/-- A common constant also works at the two observation endpoints. -/
theorem step_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t, |t| ≤ T → ∀ᶠ h in 𝓝 (0:ℝ),
      ‖γ (t+h) - γ t‖ ≤ C * |h| := by
  let r := (T+ε)/2
  have hr : T < r := by unfold r; linarith only [q.margin]
  have hr' : r < ε := by unfold r; linarith only [q.margin]
  have hc (t : ℝ) (ht : t ∈ Icc (-r) r) : ContDiffAt ℝ 1 γ t :=
    (q.smooth t (abs_lt.mp ((abs_le.mpr ht).trans_lt hr'))).of_le (by simp)
  have hD : ContinuousOn (fderiv ℝ γ) (Icc (-r) r) :=
    fun t ht => ((hc t ht).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt
  have hk : IsCompact (Icc (-r) r) := isCompact_Icc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (f:=fderiv ℝ γ) hD
  refine ⟨max 1 C,le_max_left _ _,fun t ht => ?_⟩
  have hi := abs_lt.mp (ht.trans_lt hr)
  filter_upwards [(shifted t).eventually (Icc_mem_nhds hi.1 hi.2)] with h hh
  have hle := (convex_Icc (-r) r : Convex ℝ (Icc (-r) r)).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hc x hx).differentiableAt le_rfl)
    (fun x hx => (hC x hx).trans (le_max_right (1:ℝ) C))
    (abs_le.mp (ht.trans hr.le)) hh
  rwa [add_sub_cancel_left,Real.norm_eq_abs] at hle

#print axioms along
#print axioms step_bound

end Segment
end ADM.Quantum.Motion.Moving

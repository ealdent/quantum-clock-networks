import TorusMixData

/-! # Zero extension respects ADM data and every retained Hamiltonian derivative -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Mix
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites waveSum rayCosine)
open EinsteinVertex (wave₁ wave₂ wave₃ k₁ k₂ k₃ A₁ A₂ A₃)
open LatticeTT (TT tensor freq)
open LatticeShear (bending)
open LatticeCharge (idx)
open LatticeLift
open Response (Evolution window)

variable {S T : Finset Site} {s r c : ℝ} {n : ℕ}

variable {t : ℝ}

def up (h : S ⊆ T) : Coord S →L[ℝ] Coord T :=
  (homAngle S).prod ((LatticeChart.embedCoord h).comp (waveAngle S))

def includeData (h : S ⊆ T) : Input S →L[ℝ] Input T :=
  (lengthAngle S).prod (((up h).comp (xAngle S)).prod ((up h).comp (pAngle S)))

theorem up_field (h : S ⊆ T) (x : Coord S) : field (up h x) = field x := by
  change uniform x.1 + LatticeChart.field (LatticeChart.embedCoord h x.2) = _
  rw [LatticeChart.field_embedCoord,field]

theorem include_apply (h : S ⊆ T) (d : Input S) :
    includeData h d = (d.1,up h d.2.1,up h d.2.2) := rfl

theorem include_origin (h : S ⊆ T) (r : ℝ) :
    includeData h (r,0,0) = (r,0,0) := by simp [include_apply]

variable (u : Chart S s c) (v : Chart T t c) (h : S ⊆ T) {d : Input S}
    (hu : Inside s u.t d) (hv : Inside t v.t (includeData h d))

include hu hv

theorem core_agrees : u.core d = v.core (includeData h d) := by
  apply Subtype.ext
  rw [← data_eq (u.core d),← data_eq (v.core _),u.phi,v.phi,u.metric hu,v.metric hv,
    include_apply,up_field]

theorem correction_agrees : u.Z d = v.Z (includeData h d) := by
  refine u.bounds.compare v.bounds u.regular v.regular u.solves v.solves
    (s := bind s u.t d) (t := bind t v.t (includeData h d))
    (core_agrees u v h hu hv) ?_ ?_
  · rw [hu.amount,hv.amount]; rfl
  · rw [hu.prepare,hv.prepare,include_apply,up_field]

theorem momentum_agrees : u.P d = v.P (includeData h d) := by
  rw [Chart.P,Chart.P,correction_agrees u v h hu hv,include_apply,up_field]

theorem data_agree : u.z d = v.z (includeData h d) ∧ u.W d = v.W (includeData h d) := by
  have hz : u.z d = v.z (includeData h d) := by
    rw [Chart.z,Chart.z,core_agrees u v h hu hv]
    rfl
  refine ⟨hz,?_⟩
  unfold Chart.W
  congr 1
  exact momentum_agrees u v h hu hv

theorem energy_agrees : u.H d = v.H (includeData h d) := by
  rw [u.coefficient hu,v.coefficient hv,Chart.scaleMomentum,Chart.scaleMomentum,
    u.physical_metric hu,v.physical_metric hv,momentum_agrees u v h hu hv,include_apply,up_field]

theorem differential_agrees :
    fderiv ℝ u.H d = (fderiv ℝ v.H (includeData h d)).comp (includeData h) := by
  have he : u.H =ᶠ[𝓝 d] v.H ∘ includeData h := by
    filter_upwards [hu.nhds,((includeData h).continuous.tendsto d).eventually hv.nhds]
      with y hy hy'
    exact energy_agrees u v h hy hy'
  rw [he.fderiv_eq]
  exact ((v.analytic_at hv).differentiableAt.hasFDerivAt.comp d (includeData h).hasFDerivAt).fderiv

theorem retained_velocity (x : Coord S) :
    coordPair (Response.flow u d).2.1 x = coordPair (Response.flow v (includeData h d)).2.1 (up h x) ∧
    coordPair (Response.flow u d).2.2 x = coordPair (Response.flow v (includeData h d)).2.2 (up h x) := by
  simp only [Response.flow,Response.velocity_pair,Response.momentum_pair,
    differential_agrees u v h hu hv,ContinuousLinearMap.comp_apply,include_apply,map_zero,and_self]

#print axioms data_agree
#print axioms differential_agrees
#print axioms retained_velocity
end ADM.Quantum.TorusModuli.Mix

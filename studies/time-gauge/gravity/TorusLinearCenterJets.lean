import TorusLinearCenterEnergy

/-! # The first two derivatives at the center of a finite cutoff of the atlas

Only a germ of the finite chart at the requested scale is used. Its radius
may depend on the section. -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter LatticeReduced
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1000000

variable {s c r : ℝ}

namespace LinearCenter

theorem ray_deriv (r : ℝ) (q p : Coord) (t : ℝ) :
    HasDerivAt (fun a : ℝ => ((r, a • q, a • p) : State)) (0,q,p) t := by
  simpa only [one_smul] using (hasDerivAt_const t r).prodMk
    (((hasDerivAt_id' t).smul_const q).prodMk ((hasDerivAt_id' t).smul_const p))

theorem tested_deriv {F : State → ℝ} (h : ContDiffAt ℝ 2 F (r,0,0)) (q p : Coord)
    (v : State) :
    HasDerivAt (fun t : ℝ => fderiv ℝ F (r, t • q, t • p) v)
      (fderiv ℝ (fderiv ℝ F) (r,0,0) (0,q,p) v) 0 := by
  have hd := (h.fderiv_right (m := 1) le_rfl).differentiableAt le_rfl
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray_deriv r q p 0) (by simp)
  simpa only [Function.comp_def, map_zero, add_zero] using
    hh.clm_apply (hasDerivAt_const (0:ℝ) v)

end LinearCenter
open LinearCenter

variable (u : Atlas s c)

theorem Atlas.cutoff_analytic {d : State} (h : Ball s u.t d) (S : Finset Site) :
    AnalyticAt ℝ (u.H ∘ cutoff S) d :=
  (u.analytic_H (h.truncate S)).comp ((cutoff S).analyticAt d)

/-- The radial germ comes from the finite chart centered at r, irrespective of s. -/
theorem Atlas.cutoff_ray_germ (hr : Ball s u.t (r,0,0)) {S : Finset Site}
    (v : TorusModuli.Chart S r c) (q p : Coord) :
    (fun t : ℝ => (u.H ∘ cutoff S) (r, t • q, t • p)) =ᶠ[𝓝 0]
      fun t => v.H (TorusModuli.ray r (projectCoord S q) (projectCoord S p) t) := by
  have hγ := (ray_deriv r q p 0).continuousAt.tendsto
  simp only [zero_smul] at hγ
  filter_upwards [hγ.eventually hr.nhds,
    v.near.self_of_nhds.ray (projectCoord S q) (projectCoord S p)] with t ht hv
  have hu := ht.truncate S
  have e : cutoff S (r, t • q, t • p) =
      includeFinite S (TorusModuli.ray r (projectCoord S q) (projectCoord S p) t) := by
    change includeFinite S (r, projectCoord S (t • q), projectCoord S (t • p)) = _
    rw [map_smul, map_smul]
    rfl
  simp only [Function.comp_apply, e] at hu ⊢
  exact (u.restriction v hu hv).2.2.2

/-- Identify the actual derivatives without differentiating an asymptotic remainder. -/
theorem Atlas.cutoff_center_ray (hr : Ball s u.t (r,0,0)) (S : Finset Site) (q p : Coord) :
    fderiv ℝ (u.H ∘ cutoff S) (r,0,0) (0,q,p) = 0 ∧
    fderiv ℝ (fderiv ℝ (u.H ∘ cutoff S)) (r,0,0) (0,q,p) (0,q,p) =
      2 * quadratic r (TorusModuli.field (projectCoord S q))
        (TorusModuli.field (projectCoord S p)) := by
  obtain ⟨v⟩ := TorusModuli.chart_exists S r u.branch
  let x := projectCoord S q
  let y := projectCoord S p
  let F := u.H ∘ cutoff S
  let γ := fun t : ℝ => ((r, t • q, t • p) : State)
  have hv := v.near.self_of_nhds
  have hg := u.cutoff_ray_germ hr v q p
  have hf : (fun t => F (γ t)) =ᶠ[𝓝 (0:ℝ)] fun t => t^2 * v.factor r x y t := by
    filter_upwards [hg, v.factorization hv x y] with t ht he using ht.trans he
  have hγ := (ray_deriv r q p 0).continuousAt.tendsto
  simp only [zero_smul] at hγ
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun a => F (γ a))
      (fderiv ℝ F (γ t) (0,q,p)) t := by
    filter_upwards [hγ.eventually hr.nhds] with t ht
    have he := (u.cutoff_analytic ht S).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (ray_deriv r q p t)
    exact he
  have h₀ : F (γ 0) = 0 := by simpa using hf.self_of_nhds
  have h₁ : fderiv ℝ F (γ 0) (0,q,p) = 0 := by
    apply hd.self_of_nhds.unique
    refine HasDerivAt.congr_of_eventuallyEq ?_ hf
    simpa using ((hasDerivAt_id' (0:ℝ)).pow 2).mul (v.factor_derivative hv x y)
  have h₂ := tested_deriv (u.cutoff_analytic hr S).contDiffAt q p (0,q,p)
  have hs := LatticeChart.second_limit h₀ h₁ hd h₂
  have hl : Tendsto (fun t => F (γ t) / t^2) (𝓝[≠] 0)
      (𝓝 (quadratic r (TorusModuli.field x) (TorusModuli.field y))) := by
    refine (v.quadratic_limit hv x y).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hg] with t ht
    exact congrArg (· / t^2) ht.symm
  refine ⟨by simpa only [γ, zero_smul] using h₁, ?_⟩
  rw [← tendsto_nhds_unique hs hl]
  ring

/-- Polarization at the level of the Fréchet Hessian keeps both shear sectors. -/
theorem Atlas.cutoff_center_hessian (hr : Ball s u.t (r,0,0)) (S : Finset Site)
    (q p x y : Coord) :
    fderiv ℝ (fderiv ℝ (u.H ∘ cutoff S)) (r,0,0) (0,q,p) (0,x,y) =
      LinearCenter.cross r (projectCoord S q) (projectCoord S p) (projectCoord S x) (projectCoord S y) := by
  have h : ContDiffAt ℝ 2 (u.H ∘ cutoff S) (r,0,0) := (u.cutoff_analytic hr S).contDiffAt
  have hs := h.isSymmSndFDerivAt (by simp) (0,x,y) (0,q,p)
  have he : ((0,q+x,p+y) : State) = (0,q,p) + (0,x,y) := by simp [Prod.mk_add_mk]
  have hsum := (u.cutoff_center_ray hr S (q+x) (p+y)).2
  simp only [he, map_add, ContinuousLinearMap.add_apply] at hsum
  rw [hs, (u.cutoff_center_ray hr S q p).2, (u.cutoff_center_ray hr S x y).2,
    energy_add] at hsum
  linarith only [hsum]

#print axioms LinearCenter.tested_deriv
#print axioms Atlas.cutoff_ray_germ
#print axioms Atlas.cutoff_center_ray
#print axioms Atlas.cutoff_center_hessian
end ADM.Quantum.TorusAtlas

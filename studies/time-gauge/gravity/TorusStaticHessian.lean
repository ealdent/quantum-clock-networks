import TorusStaticTaylor

/-! # The exact second differential at arbitrary static shape -/
noncomputable section
namespace ADM.Quantum.Osgood.Static
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler LatticeLift LatticeReduced
open LatticeChart (Complement Mcost scalarEq vectorEq shifted)
open LatticeAtlas (Free)
open TorusModuli (Hom uniform)
open TorusAtlas (Atlas Ball Coord frame frame_free line)
open TorusAtlas.Clip (Window domain domain_iff)
open EinsteinKinetic (MatJet)
open Real (exp)
variable {s c a r : ℝ} {u : Atlas s c} {e : Hom} {x p : Coord}

theorem line_tangent (r : ℝ) (e : Hom) (x p : Coord) (t : ℝ) :
    HasDerivAt (path r e x p) (0,x,p) t := by
  simpa only [one_smul] using
    ((hasDerivAt_id' t).smul_const ((0,x,p) : TorusAtlas.State)).const_add (staticState r e)

variable (hd : Ball s u.t (staticState r e)) (x p : Coord)
include hd

theorem radial : fderiv ℝ u.H (staticState r e) (0,x,p) = 0 ∧
    staticHessian u e r x p = 2 * quotient u r e x p 0 := by
  let γ := path r e x p
  let D := fun t => fderiv ℝ u.H (γ t) (0,x,p)
  have hz : γ 0 = staticState r e := TorusAtlas.line_zero _ _
  have hder : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun t => u.H (γ t)) (D t) t := by
    filter_upwards [TorusAtlas.line_inside u hd x p] with t ht
    exact (u.analytic_H ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (line_tangent r e x p t)
  obtain ⟨hc,hq⟩ := taylor hd x p
  have h₀ : u.H (γ 0) = 0 := by rw [hz,energy_zero hd]
  have h₁ : D 0 = 0 := by
    apply hder.self_of_nhds.unique
    rw [hasDerivAt_iff_tendsto_slope]
    have hv : Tendsto (fun t : ℝ => t * quotient u r e x p t) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_mul] using
        ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).mul hc.tendsto).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    refine hv.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hq] with t ht htq
    change t ≠ 0 at ht
    rw [slope_def_field,h₀,sub_zero,sub_zero,show u.H (γ t) = _ from htq]
    field_simp
  have h₂ : HasDerivAt D (staticHessian u e r x p) 0 := by
    have h : ContDiffAt ℝ 2 u.H (staticState r e) := (u.analytic_H hd).contDiffAt
    have h' := (h.fderiv_right (m:=1) le_rfl).differentiableAt le_rfl
    have h'' := h'.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_tangent r e x p 0) hz.symm
    simpa only [Function.comp_def,map_zero,add_zero] using
      h''.clm_apply (hasDerivAt_const (0:ℝ) ((0,x,p) : TorusAtlas.State))
  have hs := LatticeChart.second_limit h₀ h₁ hder h₂
  have hl : Tendsto (fun t => u.H (γ t) / t^2) (𝓝[≠] 0)
      (𝓝 (quotient u r e x p 0)) := by
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hq] with t ht htq
    change t ≠ 0 at ht
    rw [show u.H (γ t) = _ from htq]
    field_simp
  refine ⟨by simpa only [D,hz] using h₁, ?_⟩
  rw [← tendsto_nhds_unique hs hl]
  ring

theorem hessian : staticHessian u e r x p =
    2 * exp r * (avg (kinetic (center u e r) (response u r e x p)) -
      TorusStaticCurv.coeff (center u e r) (frame x)) := by
  rw [(radial hd x p).2,quotient,coefficient_zero,shape_zero,mul_assoc]

#print axioms line_tangent
#print axioms radial
#print axioms hessian

end ADM.Quantum.Osgood.Static

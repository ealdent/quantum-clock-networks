import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic

/-! # Third directional derivatives from a removable quadratic factor -/
noncomputable section
namespace ADM.Quantum.ScaleTT.Triple
open Filter
open scoped Topology
set_option maxHeartbeats 500000

/-- Dividing an analytic germ by its double zero shifts the series twice.
The given factor need only be differentiable at zero. -/
theorem coeff_three {f a : ℝ → ℂ} {p : FormalMultilinearSeries ℝ ℝ ℂ} {c : ℂ}
    (hf : HasFPowerSeriesAt f p 0) (he : ∀ᶠ t in 𝓝 (0:ℝ), f t = t^2 • a t)
    (ha : HasDerivAt a c 0) : p.coeff 3 = c := by
  have h₀ : f 0 = 0 := by simpa using he.self_of_nhds
  have hd : HasDerivAt f 0 0 := by
    have ht : HasDerivAt (fun t : ℝ => t^2 • a t) 0 0 := by
      change HasDerivAt (((fun t : ℝ => t) ^ 2) • a) 0 0
      simpa using ((hasDerivAt_id' (0:ℝ)).pow 2).smul ha
    exact ht.congr_of_eventuallyEq he
  have h₂ := hf.has_fpower_series_dslope_fslope.has_fpower_series_dslope_fslope
  have hg : dslope (dslope f 0) 0 =ᶠ[𝓝[≠] (0:ℝ)] a := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds he] with t ht ht'
    change t ≠ 0 at ht
    have e₁ := sub_smul_dslope f 0 t
    have e₂ := sub_smul_dslope (dslope f 0) 0 t
    rw [sub_zero,h₀,sub_zero,ht'] at e₁
    rw [sub_zero,dslope_same,hd.deriv,sub_zero] at e₂
    apply (smul_right_inj (pow_ne_zero 2 ht)).mp
    rw [← e₁,sq,mul_smul,e₂]
  have hg₀ := tendsto_nhds_unique_of_eventuallyEq
    (h₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hg
  have hd₂ : deriv (dslope (dslope f 0) 0) 0 = p.fslope.fslope.coeff 1 := h₂.deriv
  rw [FormalMultilinearSeries.coeff_fslope,FormalMultilinearSeries.coeff_fslope] at hd₂
  exact hd₂.symm.trans
    (ha.congr_of_eventuallyEq (eventuallyEq_nhds_of_eventuallyEq_nhdsNE hg hg₀)).deriv

/-- A ray factorization determines the diagonal of the third real Fréchet derivative. -/
theorem third_ray {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x v : E} {a : ℝ → ℂ} {c : ℂ}
    (hf : AnalyticAt ℝ f x) (he : ∀ᶠ t in 𝓝 (0:ℝ), f (x + t • v) = t^2 • a t)
    (ha : HasDerivAt a c 0) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v v v = 6 * c := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hg : AnalyticAt ℝ (fun y => f (x + y)) 0 :=
    hf.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x)
  obtain ⟨p,hp⟩ := hg
  have hl : HasFPowerSeriesAt (fun t : ℝ => f (x + t • v)) (p.compContinuousLinearMap L) 0 :=
    HasFPowerSeriesAt.compContinuousLinearMap (u := L) (x := 0)
      (f := fun y => f (x + y)) (pf := p) (by rwa [map_zero])
  have hc := coeff_three hl he ha
  simp only [FormalMultilinearSeries.coeff,FormalMultilinearSeries.compContinuousLinearMap_apply,
    Function.comp_def,L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    Pi.one_apply,one_smul] at hc
  obtain ⟨ρ,hρ⟩ := hp
  have h₃ := hρ.factorial_smul v 3
  rw [hc,iteratedFDeriv_comp_add_left,add_zero,iteratedFDeriv_succ_apply_right (n:=2),
    iteratedFDeriv_two_apply] at h₃
  norm_num [Nat.factorial, nsmul_eq_mul, Fin.init] at h₃
  exact h₃.symm

#print axioms coeff_three
#print axioms third_ray
end ADM.Quantum.ScaleTT.Triple

import ScaleTTKernel

/-! # The normalized coherent envelope preserves the vertical Hessian -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeChart Bargmann
open LatticeTT (freqSq freq)
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000


section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {d : E →L[ℝ] F}
  {a : E → ℝ} {H : F → ℝ}

private theorem grad_pull (ha : DifferentiableAt ℝ a x)
    (hh : DifferentiableAt ℝ H (d x)) (w : E) :
    fderiv ℝ (fun z => ((a z * H (d z) : ℝ) : ℂ)) x w =
      (↑(a x * fderiv ℝ H (d x) (d w) + H (d x) * fderiv ℝ a x w) : ℂ) := by
  have hf := hh.hasFDerivAt.comp x d.hasFDerivAt
  have he := Complex.ofRealCLM.hasFDerivAt.comp x (ha.hasFDerivAt.mul hf)
  change fderiv ℝ (Complex.ofRealCLM ∘ (a * (H ∘ d))) x w = _
  rw [he.fderiv]
  rfl

/-- Only the Hamiltonian and its two first directional derivatives must vanish.
The derivative of the envelope need not vanish. -/
theorem envelope_hessian (ha : ContDiffAt ℝ ∞ a x) (hh : ContDiffAt ℝ ∞ H (d x))
    (hk : ContDiffAt ℝ ∞ (fun z => ((a z * H (d z) : ℝ) : ℂ)) x)
    (v w : E) (ha0 : a x = 1) (hh0 : H (d x) = 0)
    (hv : fderiv ℝ H (d x) (d v) = 0) (hw : fderiv ℝ H (d x) (d w) = 0) :
    fderiv ℝ (fderiv ℝ (fun z => ((a z * H (d z) : ℝ) : ℂ))) x v w =
      (↑(fderiv ℝ (fderiv ℝ H) (d x) (d v) (d w)) : ℂ) := by
  let K := fun z => ((a z * H (d z) : ℝ) : ℂ)
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ a) x := ha.fderiv_right (by simp)
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ H) (d x) := hh.fderiv_right (by simp)
  have h₃ : ContDiffAt ℝ ∞ (fderiv ℝ K) x := hk.fderiv_right (by simp)
  have da := (ha.differentiableAt (by simp)).hasFDerivAt
  have dh := (hh.differentiableAt (by simp)).hasFDerivAt.comp x d.hasFDerivAt
  have ea := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x
    (h₁.differentiableAt (by simp)).hasFDerivAt
  have eh := (ContinuousLinearMap.apply ℝ ℝ (d w)).hasFDerivAt.comp x
    ((h₂.differentiableAt (by simp)).hasFDerivAt.comp x d.hasFDerivAt)
  have ek := (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp x
    (h₃.differentiableAt (by simp)).hasFDerivAt
  have he := Complex.ofRealCLM.hasFDerivAt.comp x ((da.mul eh).add (dh.mul ea))
  have hv' : (fun z => fderiv ℝ K z w) =ᶠ[𝓝 x]
      (fun z => (↑(a z * fderiv ℝ H (d z) (d w) + H (d z) * fderiv ℝ a z w) : ℂ)) := by
    filter_upwards [(contDiffAt_infty.mp ha 1).eventually (by simp),
      d.continuous.continuousAt.eventually ((contDiffAt_infty.mp hh 1).eventually (by simp))]
      with z hz hy
    exact grad_pull (hz.differentiableAt (by simp)) (hy.differentiableAt (by simp)) w
  have eq := DFunLike.congr_fun (ek.unique (he.congr_of_eventuallyEq hv')) v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Function.comp_apply,Complex.ofRealCLM_apply,ha0,hh0,hv,hw,zero_mul,mul_zero,
    add_zero,one_mul] at eq
  exact eq

end

variable {S : Finset Site} {s c r : ℝ} (b : Frame) (u : LatticeChart.Chart S s c)

theorem kernel_vertical (h : Inside s u.t ((r,0,0) : Input S)) (v : Mode S → ℂ) :
    fderiv ℝ (kernel b u) (origin r) (0,v) = 0 := by
  have hh : ContDiffAt ℝ ∞ u.H (b.decode S (origin r)) := by
    rw [b.decode_origin]
    exact u.smooth_H h
  have hv : b.decode S (0,v) = (0,b.q v,b.p v) := rfl
  have he := grad_pull ((radial_smooth S).contDiffAt.exp.differentiableAt (by simp))
    (d := b.decode S) (hh.differentiableAt (by simp)) (0,v)
  rw [hv,b.decode_origin,u.stationary_vertical h,u.zero_H h,mul_zero,zero_mul,add_zero,
    Complex.ofReal_zero] at he
  exact he

theorem kernel_vertical_hessian (h : Inside s u.t ((r,0,0) : Input S))
    (v w : Mode S → ℂ) :
    fderiv ℝ (fderiv ℝ (kernel b u)) (origin r) (0,v) (0,w) =
      (crossEnergy r (b.q v) (b.p v) (b.q w) (b.p w) : ℂ) := by
  have hh : ContDiffAt ℝ ∞ u.H (b.decode S (origin r)) := by
    rw [b.decode_origin]
    exact u.smooth_H h
  have hv (x : Mode S → ℂ) : b.decode S (0,x) = (0,b.q x,b.p x) := rfl
  have hs (x : Mode S → ℂ) :
      fderiv ℝ u.H (b.decode S (origin r)) (b.decode S (0,x)) = 0 := by
    rw [hv,b.decode_origin,u.stationary_vertical h]
  have he := envelope_hessian (d := b.decode S) (H := u.H)
    ((radial_smooth S).contDiffAt.exp) hh (kernel_origin_smooth b u h)
    (0,v) (0,w) (by simp [radial,origin]) (by rw [b.decode_origin,u.zero_H h])
    (hs v) (hs w)
  rw [hv,hv,b.decode_origin,u.hessian h] at he
  exact he

#print axioms envelope_hessian
#print axioms kernel_vertical
#print axioms kernel_vertical_hessian
end ADM.Quantum.ScaleTT

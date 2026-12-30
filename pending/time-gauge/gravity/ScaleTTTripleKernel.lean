import ScaleTTKernel
import ScaleTTTripleRay

/-! # Third derivative of the exact coherent kernel on a fixed-scale ray -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open Filter
open LatticeCharge (Site)
open LatticeChart Bargmann
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S : Finset Site} {s c r : ℝ}

theorem Triple.radial_analytic (z : Phase (Mode S)) : AnalyticAt ℝ radial z := by
  unfold radial
  apply Finset.analyticAt_fun_sum
  intro i _
  let P : Phase (Mode S) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (φ := fun _ : Mode S => ℂ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Mode S → ℂ))
  have hr := (Complex.reCLM.comp P).analyticAt z
  have hi := (Complex.imCLM.comp P).analyticAt z
  simp only [Complex.normSq_apply]
  exact (hr.fun_mul hr).fun_add (hi.fun_mul hi)

theorem Triple.radial_ray (r t : ℝ) (v : Phase (Mode S)) :
    radial (origin r + t • v) = t^2 * radial v := by
  simp only [radial,origin,Prod.snd_add,zero_add,Prod.smul_snd,Pi.smul_apply,
    Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal,sq,Finset.mul_sum]

variable (b : Frame) (u : LatticeChart.Chart S s c)

theorem kernel_origin_analytic (h : Inside s u.t ((r,0,0) : Input S)) :
    AnalyticAt ℝ (kernel b u) (origin r) := by
  have hH := (u.analytic_at h).comp_of_eq ((b.decode S).analyticAt (origin r))
    (b.decode_origin r)
  exact (Complex.ofRealCLM.analyticAt _).comp
    ((Triple.radial_analytic (origin r)).rexp.fun_mul hH)

/-- The Gaussian factor has value one and vanishing first derivative.
Thus the kernel and the chart Hamiltonian have the same cubic coefficient. -/
theorem kernel_third_ray (h : Inside s u.t ((r,0,0) : Input S))
    {v : Phase (Mode S)} {x p : Coord S} (hv : b.decode S v = (0,x,p)) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (kernel b u))) (origin r) v v v =
      6 * (LatticeReduced.cubic r (field x) (field p) : ℂ) := by
  have hg : HasDerivAt (fun t : ℝ => Real.exp (t^2 * radial v)) 0 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (radial v)).exp
  have hd : HasDerivAt (fun t : ℝ => Real.exp (t^2 * radial v) * u.factor r x p t)
      (LatticeReduced.cubic r (field x) (field p)) 0 := by
    simpa using hg.fun_mul (u.factor_derivative h x p)
  refine Triple.third_ray (kernel_origin_analytic b u h) ?_ hd.ofReal_comp
  filter_upwards [u.factorization h x p] with t ht
  have he : b.decode S (origin r + t • v) = ray r x p t := by
    rw [map_add,map_smul,b.decode_origin,hv]
    simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add,add_zero,ray]
  rw [kernel,Triple.radial_ray,he,ht,Complex.real_smul]
  push_cast
  ring

#print axioms Triple.radial_analytic
#print axioms Triple.radial_ray
#print axioms kernel_origin_analytic
#print axioms kernel_third_ray
end ADM.Quantum.ScaleTT

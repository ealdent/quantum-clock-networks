import SliceWeylModeRicci

/-! # The linearized Einstein equation holds for these modes

All components of Ric - Λg have vanishing first derivative at zero
amplitude. The statement is local to first order. -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open TorusSpace HJ.Flow
open LatticeTT (Lattice TT freq freq_sq)

def residual (Λ c t : ℝ) (h : Two) (d : Three) (D : Four) (e : ℝ) : Two :=
  let g := metric h e
  let a := size c t ^ 2
  let b := a⁻¹ • inverse h e
  ricci b (riemann b
    (a • rescaledD g (logD c t) (e • d))
    (a • rescaledDD g (logD c t) (logDD c t) (e • d) (e • D)))
    - Λ • (a • g)

variable {c Λ : ℝ} {h : Two} {d : Three}

theorem residual_expression (hc : c^2 = 16*Λ/3) (t : ℝ) {e : ℝ}
    (hi : Dual (metric h e) (inverse h e)) (hg : ∀ i, h none i = 0)
    (hs : ∀ a, Symmetric (d a)) (hd : ∀ a i, d a none i = 0) (D : Four) :
    residual Λ c t h d D e =
      ricci (inverse h e) (riemann (inverse h e) (e • d) (e • D)) +
      e • ((hubble c * size c t) • d none +
        (hubble c * size c t/2 * trace (inverse h e) (d none)) • metric h e) := by
  have h₁ : metric h e none = flat none := by
    funext i
    simp [metric,hg]
  have h₂ (a : Axis) : Symmetric ((e • d) a) := by
    intro i j
    simp only [Pi.smul_apply,hs a i j]
  have h₃ (a i : Axis) : (e • d) a none i = 0 := by simp [hd]
  have hΛ : Λ = 3 * hubble c ^ 2 := by
    unfold hubble
    linarith
  dsimp only [residual]
  rw [hi.slice_ricci h₁ (e • d) (e • D) h₂ h₃,
    show (e • d) none = e • d none from rfl,trace_scale,hΛ]
  funext i j
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem residual_deriv (hc : c^2 = 16*Λ/3) (t : ℝ)
    (hi : Symmetric h) (hg : ∀ i, h none i = 0)
    (hs : ∀ a, Symmetric (d a)) (hd : ∀ a i, d a none i = 0)
    (ht : trace flat (d none) = 0) (D : Four) (i j : Axis) :
    HasDerivAt (fun e => residual Λ c t h d D e i j)
      (ricci flat (curvature D) i j + hubble c * size c t * d none i j) 0 := by
  have hf : ContinuousAt (fun e => hubble c * size c t * d none i j +
      hubble c * size c t/2 * trace (inverse h e) (d none) * metric h e i j) 0 := by
    have hr : ContinuousAt (fun e => trace (inverse h e) (d none)) 0 :=
      continuousAt_trace h (fun _ => d none) (fun _ _ => continuousAt_const)
    simp only [metric,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have hdv := deriv_linear_factor hf
  simp only [inverse_zero,ht,mul_zero,zero_mul,add_zero] at hdv
  refine ((flat_ricci_derivative h d D i j).add hdv).congr_of_eventuallyEq ?_
  filter_upwards [dual_near hi] with e he
  rw [residual_expression hc _ he hg hs hd]
  rfl

variable {p : Lattice} {A : Tensor ℝ}

/-- This computes Ric - Λg from metric components and their ordinary partials. -/
def vacuumError (Λ : ℝ) (f : DeSitter.Mode c (freq p)) (A : Tensor ℝ)
    (r t : ℝ) (y : Point) (e : ℝ) : Two :=
  let G := spacetime f p A r e
  let b := raised f p A r e t y
  ricci b (riemann b (firstAt c G t y) (secondAt c G t y)) - Λ • G t y

theorem vacuumError_eq (f : DeSitter.Mode c (freq p)) (A : Tensor ℝ)
    (r t : ℝ) (y : Point) (e : ℝ) :
    vacuumError Λ f A r t y e = residual Λ c t (perturb f p A r t y)
      (perturbD f p A r t y) (perturbDD f p A r t y) e := by
  dsimp only [vacuumError]
  rw [first_spacetime,second_spacetime]
  rfl

theorem background_vacuum (hc : c^2 = 16*Λ/3) (f : DeSitter.Mode c (freq p))
    (hA : TT p A) (r t : ℝ) (y : Point) : vacuumError Λ f A r t y 0 = 0 := by
  have hi : Dual (metric (perturb f p A r t y) 0) (inverse (perturb f p A r t y) 0) := by
    rw [metric_zero,inverse_zero]
    exact flat_dual
  have hg (i : Axis) : perturb f p A r t y none i = 0 := by
    simp [perturb,lifted]
  have hd (a i : Axis) : perturbD f p A r t y a none i = 0 := by
    simp [perturbD,lifted]
  rw [vacuumError_eq,residual_expression hc _ hi hg (perturbD_sym f p hA.1 r t y) hd]
  simp only [zero_smul,add_zero]
  funext i j
  simp [ricci,riemann,curvature,connection,dot4,trace]

/-- All sixteen vacuum equations, including the constraints, to first order. -/
theorem linearized_vacuum (hc : c^2 = 16*Λ/3) (f : DeSitter.Mode c (freq p))
    (hA : TT p A) (r t : ℝ) (y : Point) (i j : Axis) :
    HasDerivAt (fun e => vacuumError Λ f A r t y e i j) 0 0 := by
  have hg (i : Axis) : perturb f p A r t y none i = 0 := by simp [perturb,lifted]
  have hd (a i : Axis) : perturbD f p A r t y a none i = 0 := by simp [perturbD,lifted]
  have ht : trace flat (perturbD f p A r t y none) = 0 := by
    rw [perturbD,trace_scale,lifted_trace hA,mul_zero]
  have hr := residual_deriv hc t (perturb_sym f p hA.1 r t y) hg
    (perturbD_sym f p hA.1 r t y) hd ht (perturbDD f p A r t y) i j
  have he : perturbDD f p A r t y =
      waveDD p A (f.x t) (velocity f t) (acceleration f t)
        (eval y (LocalHessian.sine p r)) (eval y (LocalHessian.cosine p r)) := rfl
  rw [he,wave_ricci hA] at hr
  have ho := conformal_ode f t
  rw [prime_x,prime_velocity,freq_sq] at ho
  simp only [vacuumError_eq]
  convert hr using 1
  simp only [perturbD,amplitudeD,scalarD,Pi.smul_apply,smul_eq_mul]
  linear_combination -1/2 * eval y (LocalHessian.sine p r) * lifted A i j * ho

#print axioms residual_deriv
#print axioms background_vacuum
#print axioms linearized_vacuum
end ADM.Slice.Tidal.Mode

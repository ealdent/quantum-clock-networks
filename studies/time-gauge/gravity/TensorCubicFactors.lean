import TensorCubicDriven

/-! # Gaussian tensor factors and the one-coordinate commutator -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

abbrev One := ℝ → ℝ → ℂ

def invVol (c t : ℝ) : ℂ := ((size c t:ℂ)^3)⁻¹
def potential (c k t x : ℝ) : ℂ := (size c t:ℂ) * (k:ℂ)^2 * (x:ℂ)^2 / 4

structure Factor (c k : ℝ) (f : One) (ρ : ℝ → ℂ) : Prop where
  time : ∀ t x, DifferentiableAt ℝ (fun r => f r x) t
  space : ∀ t x, DifferentiableAt ℝ (f t) x
  second : ∀ t x, DifferentiableAt ℝ (deriv (f t)) x
  eqn : ∀ t x, Complex.I * deriv (fun r => f r x) t +
    invVol c t * deriv (deriv (f t)) x - potential c k t x * f t x = ρ t * f t x

def vacuum (c k : ℝ) : One := tensorWave c k (datum c)
def first (c k : ℝ) : One := fun t x => x * vacuum c k t x

variable {c k : ℝ}

theorem ground_factor (hc : c ≠ 0) (hk : 0 < k) :
    Factor c k (vacuum c k) 0 := by
  refine ⟨fun t x => ?_,fun t x => (Gaussian.dx (size c) (W c k) t x).differentiableAt,
    fun t x => (Gaussian.dxx (size c) (W c k) t x).differentiableAt,fun t x => ?_⟩
  · exact (Gaussian.dt (size c) (W c k) k
      (continuous_iff_continuousAt.mpr fun r => (size_deriv c r).continuousAt)
      (size_pos c) (width_deriv c k _ hc (right_ne_zero_of_mul (damped hc).ne')) t x
      (width_pos c k _ hc hk (damped hc) t)).differentiableAt
  · rw [vacuum,evolves c k _ hc hk (damped hc)]
    simp only [Pi.zero_apply,invVol,potential]
    ring

theorem vacuum_ne (hc : c ≠ 0) (hk : 0 < k) (t x : ℝ) :
    vacuum c k t x ≠ 0 := by
  have hp := width_pos c k _ hc hk (damped hc) t
  rw [vacuum,tensorWave,Gaussian.psi]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by unfold Gaussian.amplitude; positivity))
    (Complex.exp_ne_zero _)

theorem first_dx (c k t x : ℝ) : HasDerivAt (first c k t)
    (vacuum c k t x + (x:ℂ) * deriv (vacuum c k t) x) x := by
  have h := (Gaussian.dx (size c) (W c k) t x).differentiableAt.hasDerivAt
  simpa only [Complex.ofReal_one,one_mul] using (hasDerivAt_id' x).ofReal_comp.mul h

theorem first_dxx (c k t x : ℝ) : HasDerivAt (deriv (first c k t))
    (2 * deriv (vacuum c k t) x + (x:ℂ) * deriv (deriv (vacuum c k t)) x) x := by
  have a : DifferentiableAt ℝ (vacuum c k t) x := (Gaussian.dx _ _ _ _).differentiableAt
  have b : DifferentiableAt ℝ (deriv (vacuum c k t)) x := (Gaussian.dxx _ _ _ _).differentiableAt
  rw [show deriv (first c k t) = _ from funext fun u => (first_dx c k t u).deriv]
  convert a.hasDerivAt.add ((hasDerivAt_id' x).ofReal_comp.mul b.hasDerivAt) using 1
  simp only [Complex.ofReal_one]
  ring

def shift (c k t : ℝ) : ℂ := 2 * Complex.I * invVol c t * W c k t

theorem excited_factor (hc : c ≠ 0) (hk : 0 < k) :
    Factor c k (first c k) (shift c k) := by
  have h := ground_factor hc hk
  refine ⟨fun t x => (h.time t x).const_mul _,fun t x => (first_dx _ _ _ _).differentiableAt,
    fun t x => (first_dxx _ _ _ _).differentiableAt,fun t x => ?_⟩
  rw [(first_dxx c k t x).deriv]
  unfold first
  rw [deriv_const_mul _ (h.time t x)]
  have d : deriv (vacuum c k t) x = Complex.I * W c k t * x * vacuum c k t x :=
    (Gaussian.dx _ _ _ _).deriv
  have e := h.eqn t x
  rw [Pi.zero_apply,zero_mul] at e
  rw [d,shift]
  linear_combination (x:ℂ) * e

#print axioms ground_factor
#print axioms vacuum_ne
#print axioms first_dx
#print axioms first_dxx
#print axioms excited_factor

end ADM.Quantum.HJ.TensorCubic

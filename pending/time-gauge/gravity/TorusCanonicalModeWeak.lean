import TorusCanonicalModeShift

/-! # An exact weak field identity for the bounded two-kick detector -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

variable {q : Profile δ'} {d : Slot}
variable (F : Line q d ν)

variable {F : Line q d ν} {V : Device} {z : ℂ}

/-- Differentiate bounded matrix coefficients. In particular the proof
does not suppose that V preserves the domain of a field operator. -/
theorem shifts.weak (hv : shifts F V z) (γ : ℂ) (u : Fock.Core) :
    γ * ⟪embed u,V F.vector⟫_ℂ =
      -(γ * conj z + conj γ * z) * ⟪embed u,V (embed ground)⟫_ℂ +
        ⟪embed (phi F γ u),V (embed ground)⟫_ℂ := by
  let P := U (needle F γ) (needle_sum F γ) (needle_zero F γ)
  let c := -Complex.I * (γ * conj z + conj γ * z)
  have eq (r : ℝ) :
      ⟪star V (embed u),P r (embed ground)⟫_ℂ =
        Complex.exp ((r:ℂ)*c) * ⟪P (-r) (embed u),V (embed ground)⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.mul_apply]
    have he : V * P r = Complex.exp ((r:ℂ)*c) • (P r * V) := hv γ r
    rw [he,ContinuousLinearMap.smul_apply,inner_smul_right,ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
      show star (P r) = P (-r) from Fock.Pulse.U_star ..]
  have hg : HasDerivAt (fun r => P r (embed ground)) (Complex.I • (γ • F.vector)) 0 := by
    have hh := U_deriv (needle_sum F γ) (needle_zero F γ) ground 0
    rw [U_zero,ContinuousLinearMap.one_apply] at hh
    have he : embed (phi F γ ground) = γ • F.vector := by rw [phi_ground,map_smul]; rfl
    rw [show embed (Fock.radiation _ _ _ ground) = γ • F.vector from he] at hh
    exact hh
  have hu : HasDerivAt (fun r => P (-r) (embed u)) (-(Complex.I • embed (phi F γ u))) 0 := by
    have h := (U_deriv (needle_sum F γ) (needle_zero F γ) u (-(0:ℝ))).scomp
      (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
    simp only [Function.comp_def,neg_zero,neg_smul,one_smul,U_zero,ContinuousLinearMap.one_apply] at h
    exact h
  have ho : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) (0:ℝ) := Complex.ofRealCLM.hasDerivAt
  have h₁ := (hasDerivAt_const (0:ℝ) (star V (embed u))).inner ℂ hg
  have h₂ := (ho.mul_const c).cexp.mul (hu.inner ℂ (hasDerivAt_const (0:ℝ) (V (embed ground))))
  simp_rw [eq] at h₁
  have h := h₁.unique h₂
  simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,neg_zero,
    inner_zero_left,inner_zero_right,zero_add,add_zero,inner_neg_left,inner_smul_right,
    inner_smul_left,Complex.conj_I,neg_mul,neg_neg,P,U_zero,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,c] at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination h

#print axioms shifts.weak

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator

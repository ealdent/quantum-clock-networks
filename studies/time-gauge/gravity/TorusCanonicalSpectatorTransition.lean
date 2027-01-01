import TorusCanonicalSpectatorMeter

/-! # Detecting a vacuum to one-graviton transition at finite pulse strength -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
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

private theorem reverse_deriv (q : Profile δ') (d : Slot) (y : X) (u : Fock.Core) :
    HasDerivAt (fun l : ℝ => localUnitary q d (-l) 0 y (embed u))
      (-(Complex.I • embed (ADM.Slice.Tidal.read q d 0 y u))) 0 := by
  have h := (U_deriv (packet_sum q d 0 y) (packet_zero q d 0 y) u (-(0:ℝ))).scomp
    (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  simp only [Function.comp_def,neg_zero,neg_smul,one_smul,U_zero,ContinuousLinearMap.one_apply] at h
  exact h

private theorem element_deriv (F : Line q d ν) (y z : X) :
    HasDerivAt (fun l : ℝ => ⟪F.vector,
      (localUnitary q d l 0 y * localUnitary q d (-l) 0 z) (embed ground)⟫_ℂ)
      (Complex.I * (F.reference y - F.reference z)) 0 := by
  let u := Fock.quantum F.mode F.allowed
  have eq (l : ℝ) : ⟪F.vector,
      (localUnitary q d l 0 y * localUnitary q d (-l) 0 z) (embed ground)⟫_ℂ =
      ⟪localUnitary q d (-l) 0 y (embed u),localUnitary q d (-l) 0 z (embed ground)⟫_ℂ := by
    rw [ContinuousLinearMap.mul_apply,← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint,localUnitary,Fock.Pulse.U_star]
    rfl
  simp_rw [eq]
  apply ((reverse_deriv q d y u).inner ℂ (reverse_deriv q d z ground)).congr_deriv
  simp only [neg_zero,localUnitary,U_zero,ContinuousLinearMap.one_apply,inner_neg_right,
    inner_neg_left,inner_smul_right,inner_smul_left,Complex.conj_I]
  unfold ADM.Slice.Tidal.read
  rw [Fock.radiation_sym]
  change -(Complex.I * ⟪Fock.oneGraviton F.mode F.allowed,
      embed (ADM.Slice.Tidal.read q d 0 z ground)⟫_ℂ) +
    -(-Complex.I * ⟪Fock.oneGraviton F.mode F.allowed,
      embed (ADM.Slice.Tidal.read q d 0 y ground)⟫_ℂ) = _
  rw [Fock.oneGraviton_field,Fock.oneGraviton_field,Line.reference,Line.reference]
  ring

/-- Complex off-diagonal entry of a bounded Hermitian detector. -/
def transition (F : Line q d ν) (B : Device) : ℂ :=
  ⟪F.vector,B (embed ground)⟫_ℂ

theorem transition_deriv (F : Line q d ν) (y : X) :
    HasDerivAt (fun l : ℝ => transition F (meter q d y l))
      (F.reference 0 - F.reference y) 0 := by
  have eq (l : ℝ) : star (pairKick q d y l 0) =
      localUnitary q d l 0 y * localUnitary q d (-l) 0 0 := by
    rw [pairKick]
    erw [star_mul (localUnitary q d l 0 0) (localUnitary q d (-l) 0 y)]
    simp only [localUnitary,Fock.Pulse.U_star,neg_neg]
  simp_rw [transition,meter,eq,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    inner_smul_right,inner_sub_right]
  apply (((element_deriv F 0 y).sub (element_deriv F y 0)).const_mul (-Complex.I/2)).congr_deriv
  linear_combination -(F.reference 0 - F.reference y) * Complex.I_mul_I

theorem transition_ne (F : Line q d ν) {y : X} (h : F.reference 0 ≠ F.reference y) :
    ∀ᶠ l : ℝ in 𝓝[≠] 0, transition F (meter q d y l) ≠ 0 := by
  have H := (transition_deriv F y).tendsto_nhdsNE (sub_ne_zero.mpr h)
  have hz : meter q d y 0 = 0 := by
    simp only [meter,pairKick,localUnitary,neg_zero,U_zero,mul_one]
    erw [star_one,sub_self,smul_zero]
  have hzero : transition F (meter q d y 0) = 0 := by
    rw [hz,transition,ContinuousLinearMap.zero_apply,inner_zero_right]
  rw [hzero] at H
  exact H.eventually self_mem_nhdsWithin

#print axioms transition_deriv
#print axioms transition_ne

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator

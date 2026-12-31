import TorusCanonicalSpectatorQubit

/-! # Exact interference fringe of a phase-controlled gravitational qubit -/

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

variable {q : Profile δ'} {d : Slot} (F : Line q d ν) {B : Device}

/-- Relative phase with the fixed matrix element calibrated to be real at r. -/
def spin (B : Device) (r : ℝ) : ℂ :=
  phase r * (transition F B / (‖transition F B‖ : ℂ))

def qubit (B : Device) (r : ℝ) : Fock.Space := balanced F (spin F B r)

theorem spin_norm (h : transition F B ≠ 0) (r : ℝ) : ‖spin F B r‖ = 1 := by
  rw [spin,norm_mul,phase_norm,one_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]

theorem qubit_unit (h : transition F B ≠ 0) (r : ℝ) : ‖qubit F B r‖ = 1 :=
  balanced_unit F (spin_norm F h r)

theorem qubit_orthogonal (h : transition F B ≠ 0) (r : ℝ) :
    ⟪qubit F B r,qubit F B (r+π)⟫_ℂ = 0 := by
  have hπ : phase π = -1 := Complex.exp_pi_mul_I
  have he : spin F B (r+π) = -spin F B r := by
    rw [spin,spin,phase_add,hπ,mul_neg_one,neg_mul]
  rw [qubit,qubit,he,balanced_pair F (spin_norm F h r)]

private theorem unit_direction {z : ℂ} (h : z ≠ 0) :
    conj (z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ) := by
  have he : (‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ he]

theorem qubit_mean (hs : IsSelfAdjoint B) (h : transition F B ≠ 0) (r η : ℝ) :
    mean (Fock.flow η (qubit F B r)) B =
      center F B + ‖transition F B‖ * Real.cos (ν * η - r) := by
  have hn : ‖spin F B r * phase (-(ν * η))‖ = 1 := by
    rw [norm_mul,spin_norm F h,phase_norm,one_mul]
  have heq : conj (spin F B r * phase (-(ν * η))) * transition F B =
      (‖transition F B‖ : ℂ) * phase (ν * η - r) := by
    rw [spin,map_mul,map_mul,← phase_neg,← phase_neg,neg_neg,sub_eq_add_neg,phase_add]
    conv_rhs => lhs; rw [← unit_direction h]
    ring
  rw [qubit,balanced_flow,balanced_mean F hs hn,heq,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,phase,Complex.exp_ofReal_mul_I_re]

theorem qubit_response (hs : IsSelfAdjoint B) (h : transition F B ≠ 0)
    (s c r t : ℝ) : responseAt s c (qubit F B r) B t =
      center F B + ‖transition F B‖ * Real.cos (ν * epoch s c t - r) :=
  qubit_mean F hs h r _

theorem opposite (hs : IsSelfAdjoint B) (h : transition F B ≠ 0)
    (s c r t : ℝ) : responseAt s c (qubit F B r) B t + responseAt s c (qubit F B (r+π)) B t =
      2 * center F B := by
  rw [qubit_response F hs h,qubit_response F hs h,← sub_sub,Real.cos_sub_pi]
  ring

#print axioms spin_norm
#print axioms qubit_unit
#print axioms qubit_orthogonal
#print axioms qubit_mean
#print axioms qubit_response
#print axioms opposite

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator

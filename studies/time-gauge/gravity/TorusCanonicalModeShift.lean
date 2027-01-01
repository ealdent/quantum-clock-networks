import TorusCanonicalNeedle

/-! # A pair of tidal kicks translates one mode by an explicit number -/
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

/-- Weyl pairing of one marked mode with a general kick or kick product. -/
def shifts (V : Device) (z : ℂ) : Prop :=
  ∀ γ : ℂ, ∀ r : ℝ,
    V * U (needle F γ) (needle_sum F γ) (needle_zero F γ) r =
      Complex.exp ((r:ℂ) * (-Complex.I * (γ * conj z + conj γ * z))) •
      (U (needle F γ) (needle_sum F γ) (needle_zero F γ) r * V)

theorem local_shift (y : X) (l : ℝ) :
    shifts F (localUnitary q d l 0 y) (Complex.I * (l:ℂ) * F.reference y) := by
  intro γ r
  rw [localUnitary,Fock.Pulse.exchange_sum (packet_sum q d 0 y) (packet_zero q d 0 y)
    (needle_sum F γ) (needle_zero F γ) (needle_overlap F (packet q d 0 y) γ)]
  congr 2
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,Line.reference]
  linear_combination (-(l:ℂ) * r * (γ * conj (packet q d 0 y F.mode) -
    conj γ * packet q d 0 y F.mode)) * Complex.I_mul_I

theorem shifts.mul {F : Line q d ν} {V W : Device} {z w : ℂ}
    (hv : shifts F V z) (hw : shifts F W w) : shifts F (V * W) (z+w) := by
  intro γ r
  let T := U (needle F γ) (needle_sum F γ) (needle_zero F γ) r
  let e (x : ℂ) := (r:ℂ) * (-Complex.I * (γ * conj x + conj γ * x))
  have h₁ (x : Fock.Space) : V (T x) = Complex.exp (e z) • T (V x) :=
    DFunLike.congr_fun (hv γ r) x
  have h₂ (x : Fock.Space) : W (T x) = Complex.exp (e w) • T (W x) :=
    DFunLike.congr_fun (hw γ r) x
  apply ContinuousLinearMap.ext
  intro x
  change V (W (T x)) = Complex.exp (e (z+w)) • T (V (W x))
  have he : e (z+w) = e w + e z := by unfold e; rw [map_add]; ring
  rw [h₂,map_smul,h₁,smul_smul,he,Complex.exp_add]

def mark (y : X) (l : ℝ) := Complex.I * (l:ℂ) * (F.reference 0 - F.reference y)

theorem pair_shifts (y : X) (l : ℝ) : shifts F (pairKick q d y l 0) (mark F y l) := by
  have hh := (local_shift F 0 l).mul (local_shift F y (-l))
  rw [Complex.ofReal_neg,mul_neg,neg_mul,← sub_eq_add_neg,← mul_sub] at hh
  exact hh

#print axioms local_shift
#print axioms shifts.mul
#print axioms pair_shifts

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator

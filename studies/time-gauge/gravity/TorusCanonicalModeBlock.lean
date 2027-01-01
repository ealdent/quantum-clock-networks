import TorusCanonicalModeWeak

/-! # The exact vacuum and one-quantum entries of every displacement -/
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

def seedValue (V : Device) := ⟪embed ground,V (embed ground)⟫_ℂ

theorem shifts.row (hv : shifts F V z) (u : Fock.Core) :
    ⟪embed u,V F.vector⟫_ℂ = -(conj z) * ⟪embed u,V (embed ground)⟫_ℂ +
      (2:ℂ)⁻¹ * ⟪embed (phi F 1 u + Complex.I • phi F Complex.I u),V (embed ground)⟫_ℂ := by
  have hr := hv.weak 1 u
  have hi := hv.weak Complex.I u
  simp only [map_one,one_mul,Complex.conj_I] at hr hi
  rw [map_add,map_smul,inner_add_left,inner_smul_left,Complex.conj_I]
  apply mul_left_cancel₀ (by norm_num : (2:ℂ)≠0)
  rw [mul_add (2:ℂ),mul_inv_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
  linear_combination hr - Complex.I * hi +
    (⟪embed u,V F.vector⟫_ℂ + (conj z - z) * ⟪embed u,V (embed ground)⟫_ℂ) * Complex.I_mul_I

theorem shifts.down (hv : shifts F V z) :
    ⟪embed ground,V F.vector⟫_ℂ = -(conj z) * seedValue V := by
  have hd : phi F 1 ground + Complex.I • phi F Complex.I ground = 0 := by
    rw [phi_ground,phi_ground,one_smul,smul_smul,Complex.I_mul_I,neg_one_smul,add_neg_cancel]
  rw [hv.row,hd,map_zero,inner_zero_left,mul_zero,add_zero,seedValue]

theorem shifts.up (hv : shifts F V z) : transition F V = z * seedValue V := by
  have h := hv.weak 1 ground
  rw [map_one,one_mul,one_mul,one_mul,phi_ground,one_smul,hv.down] at h
  change -(conj z) * seedValue V = -(conj z + z) * seedValue V + transition F V at h
  linear_combination -h

theorem shifts.diagonal (hv : shifts F V z) :
    ⟪F.vector,V F.vector⟫_ℂ = (1 - conj z * z) * seedValue V := by
  have h := hv.row (excitation F)
  rw [phi_lower,map_smul,inner_smul_left,map_ofNat] at h
  change ⟪F.vector,V F.vector⟫_ℂ = -(conj z) * transition F V +
    2⁻¹ * (2 * seedValue V) at h
  rw [h,hv.up]
  ring

#print axioms shifts.row
#print axioms shifts.down
#print axioms shifts.up
#print axioms shifts.diagonal

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator

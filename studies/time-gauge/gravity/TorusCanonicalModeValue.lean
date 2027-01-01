import TorusCanonicalModeBlock

/-! # Exact tidal characteristic functions for all qubit inputs -/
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

/-- The data of a normalized qubit up to an overall phase. -/
def population (u : ℂ × ℂ) := ‖u.2‖^2
def coherence (u : ℂ × ℂ) := conj u.2 * u.1

def characteristic (m : ℝ) (b z : ℂ) :=
  (1 - (m:ℂ) * (‖z‖^2:ℝ)) + (b*z - conj (b*z))

theorem shifts.matrix_value (hv : shifts F V z) {u : ℂ × ℂ} (hu : u ∈ amplitudes) :
    ⟪state F u,V (state F u)⟫_ℂ =
      seedValue V * characteristic (population u) (coherence u) z := by
  have hp : conj u.1 * u.1 + conj u.2 * u.2 = 1 := by
    change ‖u.1‖^2 + ‖u.2‖^2 = 1 at hu
    rw [mul_comm (conj u.1),mul_comm (conj u.2),Complex.mul_conj,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,← Complex.ofReal_add,hu,
      Complex.ofReal_one]
  have ht : ⟪F.vector,V (embed ground)⟫_ℂ = z * seedValue V := hv.up
  have sq (w : ℂ) : ((‖w‖^2:ℝ):ℂ) = w * conj w := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [state,map_add,map_smul,map_smul]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,hv.down,
    ht,hv.diagonal,characteristic,population,coherence,sq,map_mul,starRingEnd_self_apply]
  unfold seedValue
  linear_combination ⟪embed ground,V (embed ground)⟫_ℂ * hp

theorem shifts.response (hv : shifts F V z) {u : ℂ × ℂ} (hu : u ∈ amplitudes) (η : ℝ) :
    ⟪Fock.flow η (state F u),V (Fock.flow η (state F u))⟫_ℂ =
      seedValue V * characteristic (population u) (coherence u * phase (ν * η)) z := by
  let v := (u.1,u.2 * phase (-(ν * η)))
  have he : Fock.flow η (state F u) = state F v := by
    rw [state,map_add,map_smul,map_smul,(Fock.ground_fixed η 0).1,line_flow,smul_smul]
    rfl
  have heq : ‖v.2‖ = ‖u.2‖ := by simp only [v,norm_mul,phase_norm,mul_one]
  have hn : v ∈ amplitudes := by
    change ‖v.1‖^2 + ‖v.2‖^2 = 1
    rw [heq]
    exact hu
  have hc : coherence v = coherence u * phase (ν * η) := by
    dsimp only [coherence,v]
    rw [map_mul,← phase_neg,neg_neg]
    ring
  rw [he,hv.matrix_value hn,hc,population,population,heq]

theorem characteristic_re (m : ℝ) (b z : ℂ) :
    (characteristic m b z).re = 1 - m * ‖z‖^2 := by
  rw [characteristic,← Complex.ofReal_mul,Complex.add_re,Complex.sub_re,Complex.one_re,
    Complex.ofReal_re,Complex.sub_re,Complex.conj_re,sub_self,add_zero]

theorem characteristic_im (m : ℝ) (b z : ℂ) :
    (characteristic m b z).im = 2 * (b*z).im := by
  rw [characteristic,← Complex.ofReal_mul,Complex.add_im,Complex.sub_im,Complex.one_im,
    Complex.ofReal_im,Complex.sub_im,Complex.conj_im]
  ring

#print axioms shifts.matrix_value
#print axioms shifts.response
#print axioms characteristic_re
#print axioms characteristic_im

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator

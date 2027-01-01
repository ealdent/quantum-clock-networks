import SliceWeylModePacket
import SliceWeylResponse
import SliceWeylProbe

/-! # Quantized Weyl derivatives in the orthonormal frame. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega sincTime)
open Projector
open Smear (Profile)
open LocalAction.Torus (chord)
open scoped InnerProduct Real
variable {δ t : ℝ} {x y : X} {p : Profile δ} {k : Momentum} {F : Momentum → ℂ}
set_option maxHeartbeats 1400000
open Quantum.LatticeTT (turn pol)
open scoped ComplexConjugate
set_option maxRecDepth 3000
open Slot
open WaveSharp (angle_sub angle_neg angle_add)
variable {ε r : ℝ} {q : Profile ε} {u v : Slot}
open Quantum.HJ.Flow
open DeSitter (eta)
open Fock (Core radiation embed)
variable {h : ℝ}

/-- Tetrad normalization in proper time, using the unperturbed orthonormal frame. -/
def scale (c h t : ℝ) := Real.sqrt h / (2 * size c t ^ 3)

def tensor (p : Profile δ) (c h : ℝ) (u : Slot) (t : ℝ) (x : X) : Fock.Mode → ℂ :=
  Complex.ofReal ((size c t ^ 2)⁻¹) • Mode.radiative p c h u t x

theorem tensor_eq (p : Profile δ) (c : ℝ) (hh : 0 ≤ h) (u : Slot) (t : ℝ) (x : X) :
    tensor p c h u t x = (scale c h t : ℂ) • packet p u (eta c t) x := by
  rw [tensor,Mode.radiative_eq p c hh,smul_smul,← Complex.ofReal_mul]
  unfold scale
  congr 2
  have hp := (size_pos c t).ne'
  field_simp

theorem tensor_sum (p : Profile δ) (c : ℝ) (hh : 0 ≤ h) (u : Slot) (t : ℝ) (x : X) :
    Summable (fun m => ‖tensor p c h u t x m‖ ^ 2) := by
  simp only [tensor_eq p c hh,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  exact (packet_sum p u _ _).mul_left _

theorem tensor_zero (p : Profile δ) (c : ℝ) (hh : 0 ≤ h) (u : Slot) (t : ℝ) (x : X) :
    ∀ i, tensor p c h u t x (0,i) = 0 := by
  intro i
  simp only [tensor_eq p c hh,Pi.smul_apply,packet_zero,smul_zero]

/-- Quantize the spatially smeared radiative Weyl derivative. -/
def tidal (p : Profile δ) (c : ℝ) (hh : 0 ≤ h) (u : Slot) (t : ℝ) (x : X) :
    Module.End ℂ Core :=
  radiation (tensor p c h u t x) (tensor_sum p c hh u t x) (tensor_zero p c hh u t x)

theorem tidal_sym (p : Profile δ) (c : ℝ) (hh : 0 ≤ h)
    (u : Slot) (t : ℝ) (x : X) (a b : Core) :
    ⟪embed (tidal p c hh u t x a),embed b⟫_ℂ = ⟪embed a,embed (tidal p c hh u t x b)⟫_ℂ :=
  Fock.radiation_sym (tensor_sum p c hh u t x) (tensor_zero p c hh u t x) a b

theorem tidal_sum (p : Profile δ) (q : Profile ε) (c : ℝ) (hh : 0 ≤ h) (u v : Slot)
    (r t : ℝ) (x y : X) :
    HasSum (fun m => conj (tensor p c h u r x m) * tensor q c h v t y m -
        conj (tensor q c h v t y m) * tensor p c h u r x m)
      (((scale c h r * scale c h t : ℝ):ℂ) *
        ∑' k, kernel (p.combine q) u v (eta c t - eta c r) (x-y) k) := by
  refine ((ccr_sum (combine_area p q) u v (eta c r) (eta c t) x y).mul_left _).congr_fun ?_
  intro m
  simp only [tensor_eq _ c hh,Pi.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul]
  ring
#print axioms tensor_eq
#print axioms tensor_sum
#print axioms tensor_zero
#print axioms tidal_sym
#print axioms tidal_sum

end Tidal

end ADM.Slice

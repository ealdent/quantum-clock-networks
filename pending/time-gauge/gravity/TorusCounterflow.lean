import TorusCounterflowDetector

/-! # The sharp price of observing the phase between the two momentum sectors -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace
open Charge (outside wave budget radius)
open Sector (Supported carrier carrier_iff Restricted vacuumSet)
open TorusAtlas.Clip.Defect (Escaped Regular)
open TorusAtlas.Clip.Boundary (particles)
open TorusRead (balanced balanced_unit)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open Chart (canonical)
variable {s c a r h : ℝ} {u : Atlas s c}

open TorusAtlas.Clip.Defect (deviation)

def fair : End := (2:ℂ)⁻¹ • (1:End)

theorem fair_regular : Regular 0 (fun _ => fair) := by
  refine ⟨⟨‖fair‖,Eventually.of_forall fun _ => le_rfl⟩,fun θ => ?_⟩
  refine tendsto_const_nhds.congr (fun p => ?_)
  have eq (A : End) : A * fair = fair * A := by
    apply ContinuousLinearMap.ext
    intro x
    change A ((2:ℂ)⁻¹ • x) = (2:ℂ)⁻¹ • A x
    rw [map_smul]
  rw [deviation,eq,sub_self]
  exact (norm_zero (E:=End)).symm

theorem fair_error (r h : ℝ) (x : ↥neutral) :
    ‖(detector r h - fair) x‖ = 1/2 * ‖x‖ := by
  let p := pair r 1 h
  have hu : ‖p‖ = 1 := unit _ _ norm_one
  change ‖⟪p,x⟫_ℂ • p - (2:ℂ)⁻¹ • x‖ = _
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 1/2 * ‖x‖)).mp
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,norm_smul,hu,mul_one,norm_inv,Complex.norm_ofNat,
    inner_smul_left,inner_smul_right,mul_left_comm,Complex.conj_mul',RCLike.re_to_complex]
  norm_num [← Complex.ofReal_pow]
  ring

theorem sharp (r h : ℝ) : ‖detector r h - fair‖ = 1/2 := by
  have hh := (detector r h - fair).le_opNorm (pair r 1 h)
  rw [fair_error,unit _ _ norm_one,mul_one,mul_one] at hh
  exact le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (fun x => (fair_error r h x).le)) hh

#print axioms fair_regular
#print axioms fair_error
#print axioms sharp

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow

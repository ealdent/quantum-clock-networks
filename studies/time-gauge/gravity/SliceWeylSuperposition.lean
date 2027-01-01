import SliceWeylEqualNumber

/-! # A single radiative state for two phase readings -/
noncomputable section
namespace ADM.Slice.Tidal
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega)
open Projector
open Smear (Profile)
open Slot
variable {δ t : ℝ} {p : Profile δ} {k : Momentum} {b : Slot}

namespace Fock
open WaveSharp.Particles (ket ket_coeff)
open Bounded (meter)
open Quantum.AntiWick (basis basis_left)

variable {m l : Mode}

theorem one_ground (hm : m.1 ≠ 0) :
    ⟪oneGraviton m hm,embed ground⟫_ℂ = 0 := by
  rw [oneGraviton_coeff]
  change j (ket 0) _ = 0
  rw [ket_coeff,if_neg (by simp)]

theorem one_orthogonal (hm : m.1 ≠ 0) (hl : l.1 ≠ 0) (hne : m ≠ l) :
    ⟪oneGraviton m hm,oneGraviton l hl⟫_ℂ = 0 := by
  rw [oneGraviton_coeff]
  change j (ket {code l}) (code m ::ₘ 0) = 0
  rw [ket_coeff,if_neg]
  intro h
  exact hne (code.injective (Multiset.singleton_inj.mp h))

def blend (hm : m.1 ≠ 0) (hl : l.1 ≠ 0) :=
  embed ground + (oneGraviton m hm + oneGraviton l hl)

theorem blend_square (hm : m.1 ≠ 0) (hl : l.1 ≠ 0) (hne : m ≠ l) :
    ‖blend hm hl‖ ^ 2 = 3 := by
  have hxy : ⟪embed ground,oneGraviton m hm + oneGraviton l hl⟫_ℂ = 0 := by
    rw [← inner_conj_symm,inner_add_left,one_ground hm,one_ground hl,add_zero,map_zero]
  rw [blend,pow_two,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hxy,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (one_orthogonal hm hl hne),
    ground_norm,oneGraviton_norm,oneGraviton_norm]
  norm_num

def source (hm : m.1 ≠ 0) (hl : l.1 ≠ 0) :=
  ((Real.sqrt 3 : ℂ)⁻¹) • blend hm hl

theorem source_unit (hm : m.1 ≠ 0) (hl : l.1 ≠ 0) (hne : m ≠ l) :
    ‖source hm hl‖ = 1 := by
  have h : ‖blend hm hl‖ = Real.sqrt 3 := by
    rw [←blend_square hm hl hne,Real.sqrt_sq (norm_nonneg _)]
  rw [source,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),h,inv_mul_cancel₀ (by positivity)]

theorem blend_response (hm : m.1 ≠ 0) (hl : l.1 ≠ 0)
    (p : Profile δ) (b : Slot) (t : ℝ) (y : X) :
    ⟪blend hm hl,meter 2 p b t y (blend hm hl)⟫_ℂ =
      packet p b t y m + packet p b t y l + conj (packet p b t y m + packet p b t y l) := by
  let A := meter 2 p b t y
  have hc (v : Space) : ⟪embed ground,A v⟫_ℂ = conj ⟪v,A (embed ground)⟫_ℂ := by
    rw [inner_conj_symm,← ContinuousLinearMap.adjoint_inner_left]
    have hA : A.adjoint = A := by
      rw [← ContinuousLinearMap.star_eq_adjoint]; exact Bounded.meter_sa ..
    rw [hA]
  have hu := hc (oneGraviton m hm + oneGraviton l hl)
  unfold A at hu
  rw [blend,map_add,inner_add_left,inner_add_right,ground_meter,hu]
  simp only [map_add,inner_add_left,inner_add_right,one_one_meter,
    oneGraviton_meter (N := 2) (by decide),add_zero,zero_add]
  abel

theorem source_response (hm : m.1 ≠ 0) (hl : l.1 ≠ 0)
    (p : Profile δ) (b : Slot) (t : ℝ) (y : X) :
    (⟪source hm hl,meter 2 p b t y (source hm hl)⟫_ℂ).re =
      (2/3) * ((packet p b t y m).re + (packet p b t y l).re) := by
  rw [source,map_smul,inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,
    ←mul_assoc,←mul_inv,←Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num),blend_response]
  norm_num [←Complex.ofReal_inv,Complex.mul_re]
  ring

#print axioms one_ground
#print axioms one_orthogonal
#print axioms blend_square
#print axioms source_unit
#print axioms blend_response
#print axioms source_response

end Fock

end ADM.Slice.Tidal

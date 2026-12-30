import TorusAntiWickBase
import BargmannCharge

/-! # Preservation of the flat measure and the charge selection rule -/
noncomputable section
namespace ADM.Quantum.AntiWick
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

open Bargmann (phase phase_norm)

def turn {ι : Type} (w : ι → ℝ) (t : ℝ) (z : ι → ℂ) : ι → ℂ :=
  fun i => phase w t i * z i

def Invariant {ι : Type} (w : ι → ℝ) (f : (ι → ℂ) → ℝ) : Prop :=
  ∀ t z, f (turn w t z) = f z

private def unitary (a : ℂ) (ha : ‖a‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := a*z
  invFun z := a⁻¹*z
  left_inv z := by dsimp; rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (by rw [ha]; norm_num))]
  right_inv z := by dsimp; rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [ha]; norm_num))]
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by rw [RingHom.id_apply,mul_smul_comm]
  norm_map' z := by change ‖a*z‖ = ‖z‖; rw [norm_mul,ha,one_mul]

variable {ι : Type} [Fintype ι]

theorem area_turn (w : ι → ℝ) (t : ℝ) : MeasurePreserving (turn w t) (area ι) (area ι) := by
  have h (i : ι) := (unitary _ (phase_norm w t i)).measurePreserving
  exact (volume_preserving_pi h).smul_measure _

theorem integral_turn (w : ι → ℝ) (t : ℝ) (g : (ι → ℂ) → ℂ) :
    (∫ z, g (turn w t z) ∂area ι) = ∫ z, g z ∂area ι := by
  let e : (ι → ℂ) ≃ᵐ (ι → ℂ) :=
    MeasurableEquiv.piCongrRight (fun i => (unitary _ (phase_norm w t i)).toMeasurableEquiv)
  exact (area_turn w t).integral_comp e.measurableEmbedding g

def character (w : ι → ℝ) (t : ℝ) (μ : Multiset ι) :=
  Complex.exp (↑(t * (μ.map w).sum) * Complex.I)

variable [DecidableEq ι]

theorem phi_turn (w : ι → ℝ) (t : ℝ) (μ : Multiset ι) (z : ι → ℂ) :
    phi μ (turn w t z) = character w t μ * phi μ z := by
  have hm : mono μ (turn w t z) =
      character w t μ * mono μ z := by
    induction μ using Multiset.induction_on with
    | empty => simp [character]
    | cons i μ ih =>
      rw [Bargmann.mono_cons,ih,Bargmann.mono_cons]
      simp only [turn,phase,character,Multiset.map_cons,Multiset.sum_cons,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
      ring
  have ht (i : ι) : ‖turn w t z i‖ = ‖z i‖ := by simp [turn,phase_norm]
  simp only [phi,ht,coherentCoeff,hm]
  ring

theorem selection {w : ι → ℝ} {f : (ι → ℂ) → ℝ}
    (hf : Invariant w f) {μ ν : Multiset ι} (h : matrix f μ ν ≠ 0) :
    (μ.map w).sum = (ν.map w).sum := by
  by_contra he
  let t := π / ((μ.map w).sum - (ν.map w).sum)
  have hp : character w t μ *
      conj (character w t ν) = -1 := by
    rw [character,character,← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,
      Complex.conj_I,mul_neg,← sub_eq_add_neg,← sub_mul,← Complex.ofReal_sub,← mul_sub,
      show t * ((μ.map w).sum - (ν.map w).sum) = π from div_mul_cancel₀ _ (sub_ne_zero.mpr he),
      Complex.exp_pi_mul_I]
  have eq := integral_turn w t (fun z => phi μ z * (f z : ℂ) * conj (phi ν z))
  have ee : matrix f μ ν = -1 * matrix f μ ν := by
    rw [matrix,← integral_const_mul,← eq]
    apply integral_congr_ae
    filter_upwards with z
    rw [phi_turn,phi_turn,hf,map_mul,← hp]
    ring
  exact h (by linear_combination ee / 2)

#print axioms area_turn
#print axioms selection

end ADM.Quantum.AntiWick

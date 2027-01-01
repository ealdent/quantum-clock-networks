import GowdyVolumeUVCohBound

/-! # One bounded signed momentum weight for all area slices -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Coherence
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


open Product (entry entry_ket entry_le entry_inner)
variable {x y z w : Radiation} {n : ℕ}

def weight (k : ℝ) := k / ((1 + |k|)*(1 + k^2))
def major (b : ℝ) := 2*shearScale b*(1 + lip) + 2*(2*shearScale b)^2

theorem weight_cont : Continuous weight :=
  continuous_id.div (by fun_prop) (fun k => by positivity)

theorem weight_pos (hk : k ≠ 0) : 0 < weight k * k := by
  rw [weight,div_mul_eq_mul_div,← sq]
  positivity

theorem weight_nonneg (k : ℝ) : 0 ≤ weight k * k := by
  rcases eq_or_ne k 0 with rfl|h
  · simp
  exact (weight_pos h).le

theorem weight_le (k : ℝ) :
    |weight k| ≤ 1 ∧ |weight k| * |k| ≤ 1 ∧ |weight k| * |k|^2 ≤ 1 := by
  rw [weight,abs_div,abs_of_pos (by positivity : 0 < (1+|k|)*(1+k^2)),
    div_mul_eq_mul_div,div_mul_eq_mul_div]
  simp only [div_le_iff₀ (by positivity : 0 < (1+|k|)*(1+k^2)),← sq,sq_abs]
  refine ⟨?_,?_,?_⟩ <;> nlinarith [show 0 ≤ |k| * k^2 by positivity,abs_nonneg k]

theorem weight_major (k b : ℝ) :
    |weight k| * (|2*shearScale b*k| * (1+lip+2*|2*shearScale b*k|)) ≤ major b := by
  have h := shearScale_pos b
  have hl := lip_nonneg
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*shearScale b)]
  calc
    _ = 2*shearScale b*(1+lip)*(|weight k| * |k|) +
        2*(2*shearScale b)^2*(|weight k| * |k|^2) := by ring
    _ ≤ _ := add_le_add (mul_le_of_le_one_right (by positivity) (weight_le k).2.1)
      (mul_le_of_le_one_right (by positivity) (weight_le k).2.2)

theorem weighted_bound (hk : k ≠ 0) (n : ℕ) (hx : (x,y) ∈ rowGraph s k b) :
    ‖-weight k * (modeValue n ((chart k b).symm x) ((chart k b).symm x)).im‖ ≤
      major b * (‖x‖^2 + ‖y‖^2) := by
  rw [Real.norm_eq_abs,abs_mul,abs_neg]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
    (fibre_bound hk n hx)) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_major k b) (by positivity)

#print axioms weight_cont
#print axioms weight_pos
#print axioms weight_nonneg
#print axioms weight_le
#print axioms weight_major
#print axioms weighted_bound

end ADM.Gowdy.VolumeUV.Coherence

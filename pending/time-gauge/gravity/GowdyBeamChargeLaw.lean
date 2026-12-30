import GowdyBeamBessel

/-! # Scaled Noether charge is read from the same balanced occupation output -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum Operator.Spectrum.Occupation
open Defect (J)
variable {B : Prescription} (H : Strict B) {k d r h A : ℝ} {i n : ℕ}

/-- A rotation eigenvalue has the opposite sign to flux with the present
    active rotation convention. The observed spatial mean includes |k|/(2π). -/
def signed (i : ℕ) (z : Balanced) := -(freq i) * chargeAt i z / circumference

def chargeLaw (H : Strict B) (i : ℕ) (x : fixed) :=
  Coordinates.law H.eigenbasis (signed i) x

theorem charge_probability (i : ℕ) (x : fixed) (hx : ‖x‖ = 1) :
    IsProbabilityMeasure (chargeLaw H i x) :=
  Coordinates.probability _ _ hx

theorem signed_error (hh : 0 < h) (A d : ℝ) (i : ℕ) (z : Balanced) :
    (h*signed i z-d*J A)^2 =
      (h*freq i/circumference)^2 * (chargeAt i z - (-d*extent A h^2/freq i))^2 := by
  rw [← mul_pow]
  apply sq_eq_sq_iff_eq_or_eq_neg.mpr
  right
  rw [signed,extent,mul_pow,gain_sq]
  have hk := freq_pos i
  have hp := circumference_pos
  field_simp
  linear_combination circumference * d * J A * scaled_R hh

def budget (A h : ℝ) (i : ℕ) :=
  (h*freq i/circumference)^2 * (‖avgMap‖^2 * density (freq i) (extent A h)) /
    (mass A h)^2

theorem signed_finite (hh : 0 < h) (hw : 0 < mass A h) (hd : d^2 = 1)
    (hi : (data (idx h) (extent A h)).val i = launch (freq i) d (extent A h))
    (t : Time) (F : Finset Balanced) :
    (∑ z ∈ F, ‖⟪H.eigenbasis z,ψ A h t⟫_ℂ‖^2 * (h*signed i z-d*J A)^2) ≤
      budget A h i := by
  have he := charge_finite H (freq_pos i) hd hi t F
  rw [budget,le_div_iff₀ (sq_pos_of_pos hw)]
  simp only [signed_error hh,mul_left_comm (‖_‖^2) ((h*freq i/circumference)^2),← Finset.mul_sum]
  rw [mul_assoc,mul_comm _ (mass A h^2)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem signed_moment (hh : 0 < h) (hw : 0 < mass A h) (hd : d^2 = 1)
    (hi : (data (idx h) (extent A h)).val i = launch (freq i) d (extent A h))
    (t : Time) :
    Integrable (fun z => (h*z-d*J A)^2) (chargeLaw H i (ψ A h t)) ∧
      risk (chargeLaw H i (ψ A h t)) h (d*J A) ≤ budget A h i := by
  have hf := signed_finite H hh hw hd hi t
  have hs := summable_of_sum_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hf
  have hc : Continuous (fun z => (h*z-d*J A)^2) := by fun_prop
  have hN : Summable (fun z => ‖⟪H.eigenbasis z,ψ A h t⟫_ℂ‖^2 * ‖(h*signed i z-d*J A)^2‖) := by
    simpa only [Real.norm_eq_abs,abs_pow,sq_abs] using hs
  refine ⟨(Coordinates.integrable_iff _ _ _ hc).mpr hN,?_⟩
  rw [risk,chargeLaw,Coordinates.integral _ _ _ hc hN]
  exact le_of_tendsto hs.hasSum (Eventually.of_forall hf)

#print axioms signed_moment

end ADM.Gowdy.Beam

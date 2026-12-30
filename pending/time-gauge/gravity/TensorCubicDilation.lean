import TensorCubicDriven

/-! # Exact common frequency scaling of a three-wave packet -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable (T : Triple) {c : ℝ} {z : ℂ}

def N (n : ℕ) : ℝ := (n:ℝ)+1

theorem N_pos (n : ℕ) : 0 < N n := by unfold N; positivity
theorem N_ne (n : ℕ) : (N n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (N_pos n).ne'
theorem N_inv : Tendsto (fun n => (N n:ℂ)⁻¹) atTop (𝓝 0) := by
  simpa only [Function.comp_def,N,one_div,Complex.ofReal_inv,Complex.ofReal_zero] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)

namespace Triple

def dilate (n : ℕ) : Triple :=
  ⟨N n*T.x,N n*T.y,N n*T.z,mul_pos (N_pos n) T.hx,mul_pos (N_pos n) T.hy,
    mul_pos (N_pos n) T.hz⟩

theorem prod_pos : 0 < T.prod := mul_pos (mul_pos T.hx T.hy) T.hz
theorem slope_pos : 0 < T.slope := div_pos T.prod_pos T.positive

theorem dilate_sum (n : ℕ) : (T.dilate n).sum = N n * T.sum := by
  simp only [sum,dilate,mul_add]

theorem dilate_prod (n : ℕ) : (T.dilate n).prod = N n ^ 3 * T.prod := by
  simp only [prod,dilate]
  ring

theorem dilate_pairs (n : ℕ) : (T.dilate n).pairs = N n ^ 2 * T.pairs := by
  simp only [pairs,dilate]
  ring

theorem dilate_slope (n : ℕ) : (T.dilate n).slope = N n ^ 2 * T.slope := by
  rw [slope,dilate_prod,dilate_sum,slope]
  have h := N_pos n
  have e := T.positive
  field_simp

theorem dilate_offset (n : ℕ) : (T.dilate n).offset = N n * T.offset := by
  rw [offset,dilate_pairs,dilate_slope,dilate_sum,offset]
  have h := N_pos n
  have e := T.positive
  field_simp

end Triple

theorem divided_numerator (n : ℕ) (z : ℂ) :
    numerator (T.dilate n) z / (N n:ℂ)^2 =
      1/z*((N n:ℂ)⁻¹)^2 + (T.offset:ℂ)*(N n:ℂ)⁻¹ + T.slope*z := by
  rw [numerator,T.dilate_offset,T.dilate_slope]
  push_cast
  have := N_ne n
  field_simp

theorem numerator_limit (z : ℂ) : Tendsto (fun n => numerator (T.dilate n) z / (N n:ℂ)^2)
    atTop (𝓝 ((T.slope:ℂ)*z)) := by
  simp_rw [divided_numerator]
  simpa using (((N_inv.pow 2).const_mul (1/z)).add (N_inv.const_mul (T.offset:ℂ))).add_const
    ((T.slope:ℂ)*z)

#print axioms Triple.dilate_prod
#print axioms Triple.dilate_slope
#print axioms Triple.dilate_offset
#print axioms numerator_limit

end ADM.Quantum.HJ.TensorCubic

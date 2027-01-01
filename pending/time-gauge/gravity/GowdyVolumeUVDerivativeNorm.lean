import GowdyVolumeUVDerivative
import GowdyVolumeUVIsolateBase

/-! # Exact size and direction of the regular vacuum derivative -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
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

open Product (Word reference slot)
variable {k a A : ℝ}

theorem excite_orth {n m : ℕ} (hne : n ≠ m) :
    ⟪excite n Ω,excite m Ω⟫_ℂ = 0 := by
  rw [excite_apply,excite_apply,Product.slot_apply,Product.slot_apply,Product.inner_fill_right]
  simp only [Product.fill,if_neg hne.symm]
  change _ * coordinate 0 (ket 1) = _
  rw [coordinate_apply,ket_apply,if_neg (by decide : (0:ℕ) ≠ 1),mul_zero]

theorem excite_ground (m : ℕ) : ⟪Ω,excite m Ω⟫_ℂ = 0 := by
  rw [excite_apply,Product.slot_apply,Ω,Product.inner_fill_right]
  change _ * coordinate 0 (ket 1) = _
  rw [coordinate_apply,ket_apply,if_neg (by decide : (0:ℕ) ≠ 1),mul_zero]

theorem creation_excite (k A : ℝ) (n : ℕ) :
    creation k A n = (-Complex.I * (shearRate (omega k n) A:ℂ)/4) • excite n Ω := by
  rw [creation,map_smul,excite_apply]

theorem tangent_orth (A : ℝ) : ⟪Ω,tangent A⟫_ℂ = 0 := by
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := Ω)).inner (𝕜 := ℂ)
    (tangent_limit A)) (tendsto_const_nhds.congr fun N => ?_)
  simp only [inner_sum,creation_excite,inner_smul_right,excite_ground,mul_zero,Finset.sum_const_zero]

theorem creation_norm_sq (A : ℝ) (n : ℕ) :
    ‖creation 1 A n‖^2 = (Real.exp (-A)/(32*Real.pi))^2 * (1/((n:ℝ)+1)^2) := by
  rw [creation_excite,norm_smul,excite_norm,mul_one,norm_div,norm_mul,norm_neg,
    Complex.norm_I,one_mul,Complex.norm_real,shearRate_omega,one_mul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  norm_num
  field_simp
  ring

theorem tangent_sq (A : ℝ) :
    ‖tangent A‖^2 = (Real.exp (-A)/(32*Real.pi))^2 * ∑' n : ℕ, 1/((n:ℝ)+1)^2 := by
  refine tendsto_nhds_unique ((tangent_limit A).norm.pow 2)
    ((summable_sq.hasSum.tendsto_sum_nat.const_mul ((Real.exp (-A)/(32*Real.pi))^2)).congr fun N => ?_)
  change _ * (∑ n ∈ Finset.range N, 1/((n:ℝ)+1)^2) = ‖∑ n ∈ Finset.range N, creation 1 A n‖^2
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add,ih,← creation_norm_sq,pow_two,pow_two,pow_two,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)]
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro n hn
    rw [creation_excite,creation_excite,inner_smul_left,inner_smul_right,
      excite_orth (Finset.mem_range.mp hn).ne,mul_zero,mul_zero]

theorem tangent_ne (A : ℝ) : tangent A ≠ 0 := by
  have hx : 0 < ∑' n : ℕ, 1/((n:ℝ)+1)^2 :=
    summable_sq.tsum_pos (fun n => by positivity) 0 (by norm_num)
  have : 0 < ‖tangent A‖^2 := by rw [tangent_sq]; positivity
  intro h
  simp [h] at this

#print axioms excite_orth
#print axioms excite_ground
#print axioms creation_excite
#print axioms tangent_orth
#print axioms creation_norm_sq
#print axioms tangent_sq
#print axioms tangent_ne

end ADM.Gowdy.VolumeUV

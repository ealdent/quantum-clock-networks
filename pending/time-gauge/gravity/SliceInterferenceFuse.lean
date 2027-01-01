import SliceInterferenceGate

/-! # A support-selective interferometer that separates the phases perfectly -/
noncomputable section
namespace ADM.Slice.Interference
open Filter Set MeasureTheory Shift Pair
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ξ ζ : H} {d r s t σ τ : ℝ}

/-- Shift onto the first interval, gate it, then copy the coherent sum
back onto both intervals. No choice of packet shape is used. -/
def fuse (d : ℝ) : Op H :=
  (1/2 : ℂ) • ((1 + unitary d) * gate d * (1 + unitary (-d)))

theorem fuse_self (d : ℝ) : IsSelfAdjoint (fuse d) := by
  have hu (r : ℝ) : star (unitary r) = unitary (-r) := unitary_adjoint r
  rw [IsSelfAdjoint,fuse,star_smul,star_mul,star_mul,star_add,star_add,
    star_one,hu,hu,neg_neg,gate_self,← mul_assoc]
  simp

theorem fuse_apply (d : ℝ) (ψ : H) :
    let x := gate d (ψ + U (-d) ψ)
    fuse d ψ = (1/2 : ℂ) • (x + U d x) := by
  simp only [fuse,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.add_apply,unitary_apply,ContinuousLinearMap.one_apply]

theorem fuse_left (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ) :
    fuse d ξ = (1/2 : ℂ) • (ξ + U d ξ) := by
  have h : d/2 < |-d| := by rw [abs_neg,abs_of_pos hd]; exact half_lt_self hd
  simp only [fuse_apply,map_add,gate_fix hξ,gate_shift hξ h,add_zero]

theorem fuse_right (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ) :
    fuse d (U d ξ) = (1/2 : ℂ) • (ξ + U d ξ) := by
  have h : d/2 < |d| := by rw [abs_of_pos hd]; exact half_lt_self hd
  simp only [fuse_apply,← U_add,neg_add_cancel,U_zero,map_add,gate_fix hξ,gate_shift hξ h,zero_add]

theorem fuse_sum (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ) :
    fuse d (ξ + U d ξ) = ξ + U d ξ := by
  rw [map_add,fuse_left hd hξ,fuse_right hd hξ,← add_smul]
  norm_num

theorem fuse_idem (hd : 0 < d) : fuse d * fuse d = fuse d := by
  refine ContinuousLinearMap.ext fun ψ => ?_
  rw [ContinuousLinearMap.mul_apply,fuse_apply d ψ,map_smul,fuse_sum hd (gate_support d _)]

theorem fuse_split (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ) :
    fuse d (state d ξ 1) = state d ξ 1 ∧ fuse d (state d ξ (-1)) = 0 := by
  constructor
  · simp only [state,join,Complex.ofReal_one,one_smul,map_smul,fuse_sum hd hξ]
  · simp only [state,join,map_smul,map_add,fuse_left hd hξ,fuse_right hd hξ,
      Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,map_neg,add_neg_cancel,smul_zero]

theorem fuse_probability (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ) (hn : ‖ξ‖ = 1) :
    (⟪state d ξ 1,fuse d (state d ξ 1)⟫_ℂ).re = 1 ∧
    (⟪state d ξ (-1),fuse d (state d ξ (-1))⟫_ℂ).re = 0 ∧
    (⟪ξ,fuse d ξ⟫_ℂ).re = 1/2 ∧ (⟪U d ξ,fuse d (U d ξ)⟫_ℂ).re = 1/2 := by
  obtain ⟨h₁,h₂⟩ := fuse_split hd hξ
  rw [h₁,h₂,state_inner hd hξ hn,inner_zero_right,fuse_left hd hξ,fuse_right hd hξ,
    inner_smul_right,inner_smul_right,inner_add_right,inner_add_right,split_inner hd hξ,
    flip_zero (split_inner hd hξ),LinearIsometryEquiv.inner_map_map,inner_self_eq_norm_sq_to_K,hn]
  norm_num [Complex.div_re]

#print axioms fuse_self
#print axioms fuse_idem
#print axioms fuse_split
#print axioms fuse_probability

end ADM.Slice.Interference

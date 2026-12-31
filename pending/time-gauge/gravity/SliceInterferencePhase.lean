import SliceInterferenceBase

/-! # Phase-sensitive translation effect -/
noncomputable section
namespace ADM.Slice.Interference
open Filter Set MeasureTheory Shift Pair
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ξ ζ : H} {d r s t σ τ : ℝ}

/-- The support separation also kills terms shifted by two spacings. -/
theorem overlap (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ) (hn : ‖ξ‖ = 1) (σ : ℝ) :
    ⟪state d ξ σ,U d (state d ξ σ)⟫_ℂ = (σ:ℂ) / 2 := by
  have h₁ := split_inner hd hξ
  have h₂ : ⟪ξ,U d (U d ξ)⟫_ℂ = 0 :=
    disjoint_inner hξ (U_supported (shifted hξ) d) (by linarith)
  have h₃ : U d (state d ξ σ) = join σ (U d ξ) (U d (U d ξ)) := map_join (unitary d) _ _ _
  rw [h₃,state,inner_join,h₁,h₂,LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map,h₁,inner_self_eq_norm_sq_to_K,hn]
  simp

def fringe (d : ℝ) : Op H :=
  (1/2 : ℝ) • (1 : Op H) + (1/4 : ℝ) • (unitary d + unitary (-d))

theorem fringe_self (d : ℝ) : IsSelfAdjoint (fringe d) := by
  rw [IsSelfAdjoint,fringe,star_add,star_smul,star_smul,star_trivial,star_one,star_trivial,
    star_add,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,
    unitary_adjoint,unitary_adjoint,neg_neg,add_comm (unitary (-d))]

theorem fringe_mean (d : ℝ) (ψ : H) :
    (⟪ψ,fringe d ψ⟫_ℂ).re = (‖ψ‖^2 + (⟪ψ,U d ψ⟫_ℂ).re)/2 := by
  have he : ⟪ψ,U (-d) ψ⟫_ℂ = conj ⟪ψ,U d ψ⟫_ℂ := by
    rw [← (U d).inner_map_map ψ (U (-d) ψ),← U_add,add_neg_cancel,U_zero,inner_conj_symm]
  simp only [fringe,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,unitary_apply,inner_add_right,← Complex.coe_smul,
    inner_smul_right,he,Complex.add_re,Complex.re_ofReal_mul,Complex.conj_re]
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
  change 1/2 * (⟪ψ,ψ⟫_ℂ).re + _ = ((⟪ψ,ψ⟫_ℂ).re + _)/2
  ring

theorem fringe_bounds (d : ℝ) (ψ : H) :
    0 ≤ (⟪ψ,fringe d ψ⟫_ℂ).re ∧ (⟪ψ,fringe d ψ⟫_ℂ).re ≤ ‖ψ‖^2 := by
  have he := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) ψ (U d ψ))
  rw [LinearIsometryEquiv.norm_map,← sq] at he
  rw [fringe_mean]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

theorem fringe_split (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ) (hn : ‖ξ‖ = 1) :
    (⟪state d ξ 1,fringe d (state d ξ 1)⟫_ℂ).re = 3/4 ∧
    (⟪state d ξ (-1),fringe d (state d ξ (-1))⟫_ℂ).re = 1/4 ∧
    (⟪ξ,fringe d ξ⟫_ℂ).re = 1/2 ∧ (⟪U d ξ,fringe d (U d ξ)⟫_ℂ).re = 1/2 := by
  simp only [fringe_mean,overlap hd hξ hn,state_norm hd hξ hn (by norm_num : (1:ℝ)^2 = 1),
    state_norm hd hξ hn (by norm_num : (-1:ℝ)^2 = 1),
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.inner_map_map,hn,split_inner hd hξ]
  norm_num [Complex.div_re]

#print axioms overlap
#print axioms fringe_self
#print axioms fringe_bounds
#print axioms fringe_split

end ADM.Slice.Interference

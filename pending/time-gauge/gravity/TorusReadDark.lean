import TorusReadBase

/-! # Dark launch and the leading quadratic transition coefficient -/
noncomputable section
namespace ADM.Quantum.TorusRead
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 950000


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE

variable (A : Path E) (κ s : ℝ) {p q : E}

theorem transition (ho : ⟪p,q⟫_ℂ = 0) :
    Tendsto (fun t => read A κ s p q t / (t-s)^2) (𝓝[≠] s)
      (𝓝 (κ^2 * ‖⟪p,A.H s q⟫_ℂ‖^2)) := by
  have h := amplitude_derivative A κ s s p q
  rw [A.derivative,A.U_self,mul_one,A.generator_apply,inner_smul_right] at h
  have hd := (hasDerivAt_iff_tendsto_slope.mp h).norm.pow 2
  have h0 : ⟪p,A.U κ s s q⟫_ℂ = 0 := by rw [A.U_self]; exact ho
  simp only [slope_def_module,h0,sub_zero,norm_smul,norm_inv,Real.norm_eq_abs,norm_mul,
    norm_neg,Complex.norm_I,one_mul,Complex.norm_real,mul_pow,sq_abs,inv_pow] at hd
  exact hd.congr' (Eventually.of_forall fun t => by
    dsimp only [read,probability]
    rw [div_eq_inv_mul])

theorem dark_launch (ho : ⟪p,q⟫_ℂ = 0) :
    read A κ s p q s = 0 ∧ HasDerivAt (read A κ s p q) 0 s ∧
    Tendsto (fun t => read A κ s p q t / (t-s)^2) (𝓝[≠] s)
      (𝓝 (κ^2 * ‖⟪p,A.H s q⟫_ℂ‖^2)) := by
  refine ⟨?_,?_,transition A κ s ho⟩
  · simp [read_initial,probability,ho]
  · simpa only [ho,map_zero,mul_zero,Complex.zero_im] using initial_current A κ s p q

#print axioms dark_launch

end ADM.Quantum.TorusRead

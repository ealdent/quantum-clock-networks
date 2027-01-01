import TorusSharpBase

/-! # One-mode coherent matrix elements as an absolutely integrable plane integral -/
noncomputable section
namespace ADM.Quantum.Sharp
open MeasureTheory AntiWick
open scoped Topology Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {f : ℝ → ℝ} {C : ℝ}

theorem vector_zero : vector 0 = AntiWick.basis Unit 0 := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜 := ℂ),vector,coherent_norm,(basis Unit).orthonormal.1,basis_right]
  norm_num [phi,Bargmann.coherentCoeff,Bargmann.mono,Bargmann.weight]

private def coords : (ℝ × ℝ) ≃ᵐ (Unit → ℂ) :=
  Complex.measurableEquivRealProd.symm.trans (MeasurableEquiv.funUnique Unit ℂ).symm

private theorem coords_measure :
    MeasurePreserving coords ((volume : Measure ℝ).prod volume) volume := by
  rw [← Measure.volume_eq_prod]
  exact ((volume_preserving_funUnique Unit ℂ).symm _).comp
    Complex.volume_preserving_equiv_real_prod.symm

private theorem plane_integral (F : (Unit → ℂ) → ℂ) (hF : Integrable F (area Unit)) :
    (∫ z, F z ∂area Unit) =
    (π:ℂ)⁻¹ * ∫ x : ℝ, ∫ y : ℝ, F (fun _ => (⟨x,y⟩ : ℂ)) := by
  rw [area,Fintype.card_unit,pow_one,integrable_smul_measure
    (by positivity) ENNReal.ofReal_ne_top] at hF
  have hi := coords_measure.integrable_comp_of_integrable hF
  rw [area_integral,Fintype.card_unit,pow_one,Complex.real_smul,Complex.ofReal_inv,
    ← coords_measure.integral_comp coords.measurableEmbedding F]
  congr 1
  exact integral_prod _ hi

theorem bargmann_plane (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) (z w : ℂ) :
    ⟪vector z, AntiWick.operator (fun y : Unit → ℂ => f (y ()).re)
      (hf.measurable.comp (Complex.continuous_re.measurable.comp (measurable_pi_apply ())))
      (fun y => hC (y ()).re) (vector w)⟫_ℂ =
      (π:ℂ)⁻¹ * ∫ x : ℝ, ∫ y : ℝ,
        ⟪vector z,vector ⟨x,y⟩⟫_ℂ * (f x : ℂ) * ⟪vector ⟨x,y⟩,vector w⟫_ℂ := by
  rw [operator_inner]
  exact plane_integral _ (weak_integrable (fun y : Unit → ℂ => f (y ()).re)
      (hf.measurable.comp (Complex.continuous_re.measurable.comp (measurable_pi_apply ())))
      (fun y => hC (y ()).re) (vector z) (vector w))

theorem vector_overlap (z w : ℂ) :
    ⟪vector z, vector w⟫_ℂ =
      (Real.exp (-(‖w‖^2)/2) : ℂ) * Real.exp (-(‖z‖^2)/2) * Complex.exp (w * conj z) := by
  simp [vector,overlap,envelope]

#print axioms vector_zero
#print axioms bargmann_plane
#print axioms vector_overlap

end ADM.Quantum.Sharp

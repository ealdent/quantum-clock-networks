import TorusRaySpectrumPhase

/-! # Approximate eigenvalues are spectral and bound the distance to every scalar -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Ray
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open TorusUnitary (Path)
attribute [local instance] TorusUnitary.Path.realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Approx

theorem mem_spectrum {U : E →L[ℂ] E} {w : ℂ} (hw : Approx U w) :
    w ∈ spectrum ℂ U := by
  rw [spectrum.mem_iff]
  rintro ⟨u,hu⟩
  let B : E →L[ℂ] E := ↑(u⁻¹)
  have hB : B * (algebraMap ℂ (E →L[ℂ] E) w - U) = 1 := by
    rw [← hu]
    exact u.inv_val
  have hp : 0 < ‖B‖ + 1 := by positivity
  obtain ⟨x,hx,he⟩ := hw (1 / (‖B‖+1)) (by positivity)
  let y := (algebraMap ℂ (E →L[ℂ] E) w - U) x
  have hy : ‖y‖ < 1 / (‖B‖+1) := by
    rw [norm_sub_rev] at he
    exact he
  have hby : B y = x := by
    dsimp only [y]
    rw [← ContinuousLinearMap.mul_apply,hB,ContinuousLinearMap.one_apply]
  have h := B.le_opNorm y
  rw [hby,hx] at h
  have h' := (lt_div_iff₀ hp).mp hy
  nlinarith [norm_nonneg y]

theorem distance_le {U : E →L[ℂ] E} {w : ℂ} (hw : Approx U w) (z : ℂ) :
    ‖w-z‖ ≤ ‖U - z • (1 : E →L[ℂ] E)‖ := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨x,hx,he⟩ := hw ε hε
  have h₁ := (U - z • (1 : E →L[ℂ] E)).le_opNorm x
  rw [hx,mul_one,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply] at h₁
  have h₂ := norm_le_norm_sub_add ((w-z) • x) (U x - z • x)
  rw [norm_smul,hx,mul_one,sub_smul,sub_sub_sub_cancel_right,norm_sub_rev (w • x) (U x)] at h₂
  exact h₂.trans_lt (by rw [add_comm]; exact add_lt_add_of_le_of_lt h₁ he)

/-- A contraction with approximate eigenvectors at every phase is as far as
possible from every scalar, even scalars outside the unit circle. -/
theorem distance {U : E →L[ℂ] E} (hU : ‖U‖ ≤ 1)
    (ha : ∀ w : ℂ, ‖w‖ = 1 → Approx U w) (z : ℂ) :
    ‖U - z • (1 : E →L[ℂ] E)‖ = 1 + ‖z‖ := by
  apply le_antisymm
  · refine (norm_sub_le _ _).trans (add_le_add hU ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  let w := Complex.exp (↑z.arg * Complex.I)
  have hw : ‖w‖ = 1 := by simp [w,Complex.norm_exp]
  have hz : (‖z‖ : ℂ) * w = z := Complex.norm_mul_exp_arg_mul_I z
  have h := (ha (-w) (by rwa [norm_neg])).distance_le z
  have he : -w - z = -((1 + (‖z‖ : ℂ)) * w) := by rw [add_mul,one_mul,hz]; ring
  rw [he,norm_neg,norm_mul,hw,mul_one,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
  exact h

#print axioms mem_spectrum
#print axioms distance_le
#print axioms distance

end Approx

end ADM.Quantum.AntiWick.Infinite.Ray

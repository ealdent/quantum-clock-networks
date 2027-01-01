import SliceMollify
import SliceHeat
import SliceAnalyticOrbit
import SliceConfidenceHalf

/-! # Normalized analytic vectors approximate any state of finite generator norm -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence
open GroupLaw Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {x : ↥(GroupLaw.domain U)} {C a σ : ℝ}

def Extends (U : ℝ → Op E) (v : E) : Prop :=
  ∃ y : ℂ → E, v = y 0 ∧ Differentiable ℂ y ∧
    ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z)

theorem extends_smooth (hu : GroupLaw U) (x : ↥(GroupLaw.domain U)) (hσ : 0 < σ) :
    Extends U (hu.normalizedSmooth x σ).val := by
  let c := (‖mollify U x.val σ‖:ℂ)⁻¹
  refine ⟨fun z => c • ((σ:ℂ)⁻¹ • heat U x.val σ z), ?_, ?_, ?_⟩
  · dsimp only
    rw [hu.heat_zero x.val hσ,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hσ.ne')]
    rfl
  · exact ((hu.heat_diff x.val hσ).const_smul _).const_smul _
  · intro z t
    dsimp only
    rw [hu.heat_shift x.val hσ,map_smul,map_smul]

omit [CompleteSpace E] in
theorem close_overlap (hu : GroupLaw U) {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (t : ℝ) :
    ‖⟪p,U t p⟫_ℂ‖ ≤ ‖⟪q,U t q⟫_ℂ‖ + 2*‖p-q‖ := by
  have he : ⟪p,U t p⟫_ℂ = ⟪q,U t q⟫_ℂ + (⟪p-q,U t p⟫_ℂ + ⟪q,U t (p-q)⟫_ℂ) := by
    rw [inner_sub_left,map_sub,inner_sub_right]
    abel
  rw [he,two_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add le_rfl ((norm_add_le _ _).trans ?_)
  simpa only [hu.avg_orbit_norm,hp,hq,mul_one,one_mul] using add_le_add
    (norm_inner_le_norm (𝕜 := ℂ) (p-q) (U t p)) (norm_inner_le_norm (𝕜 := ℂ) q (U t (p-q)))

#print axioms extends_smooth
#print axioms close_overlap

end Confidence

end ADM.Slice

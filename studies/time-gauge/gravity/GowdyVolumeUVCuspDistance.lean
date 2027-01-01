import GowdyVolumeUVCuspMesh

/-! # The ray distance obeys a triangle inequality -/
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

variable {k a b A σ : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x y z : E}

def outside (x y : E) := y - ⟪x,y⟫_ℂ • x

theorem outside_sq (hx : ‖x‖ = 1) (y : E) :
    ‖outside x y‖^2 = ‖y‖^2 - ‖⟪x,y⟫_ℂ‖^2 := by
  have he : ⟪y,x⟫_ℂ = conj ⟪x,y⟫_ℂ := (inner_conj_symm y x).symm
  rw [outside,norm_sub_sq (𝕜 := ℂ),inner_smul_right,he,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,norm_smul,hx]
  change ‖y‖^2 - 2 * ((↑(‖⟪x,y⟫_ℂ‖^2) : ℂ).re) + (‖⟪x,y⟫_ℂ‖*1)^2 = _
  rw [Complex.ofReal_re]
  ring

theorem outside_symm (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖outside x y‖ = ‖outside y x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [outside_sq hx,outside_sq hy,hx,hy,← inner_conj_symm y x,Complex.norm_conj]

theorem outside_le (hx : ‖x‖ = 1) (y : E) : ‖outside x y‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [outside_sq hx]
  exact sub_le_self _ (sq_nonneg _)

theorem outside_tri (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    ‖outside x z‖ ≤ ‖outside y z‖ + ‖outside x y‖ := by
  have he : outside x z = outside x (outside y z) + ⟪y,z⟫_ℂ • outside x y := by
    simp only [outside,inner_sub_right,inner_smul_right,smul_sub,smul_smul,sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (outside_le hx _) ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by
    simpa only [hy,hz,one_mul] using norm_inner_le_norm (𝕜 := ℂ) y z)

theorem outside_dist (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    |‖outside x y‖ - ‖outside x z‖| ≤ ‖outside y z‖ := by
  have hw := outside_tri hx hz hy
  rw [outside_symm hz hy] at hw
  exact abs_le.mpr ⟨by linarith only [outside_tri hx hy hz],by linarith only [hw]⟩
end

#print axioms outside
#print axioms outside_sq
#print axioms outside_symm
#print axioms outside_le
#print axioms outside_tri
#print axioms outside_dist

end ADM.Gowdy.VolumeUV

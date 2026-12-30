import ModularTime.NoKick

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {u : ι → H} {v : ι → G} {J : H →ₗ[ℂ] G} {W : H →ₗᵢ[ℂ] G}
  {K κ : ℝ} {x : H} {y : G}

namespace Comparison
variable (p : Comparison u v J W K κ) (s : Start J W κ x y)
include p s

private theorem reverseOne (l : List ι) (i : ι) (z : H) :
    ‖⟪W z,no (v i) (path v l y)-W (no (u i) (path u l x))⟫_ℂ‖ ≤
      ‖⟪W (no (u i) z), path v l y-W (path u l x)⟫_ℂ‖ +
      (5+2*K)*κ^2 * ‖⟪u i,z⟫_ℂ‖ + ‖⟪v i,path v l y⟫_ℂ‖*(κ^2*‖z‖) := by
  let Y := path v l y
  let X := path u l x
  have eq : ⟪W z,no (v i) Y-W (no (u i) X)⟫_ℂ =
      ⟪W (no (u i) z),Y-W X⟫_ℂ -
      ⟪v i-W (u i),Y⟫_ℂ*⟪z,u i⟫_ℂ - ⟪v i,Y⟫_ℂ*⟪W z,v i-W (u i)⟫_ℂ := by
    simp only [no,map_sub,map_smul,inner_sub_right,inner_sub_left,inner_smul_right,
      inner_smul_left,inner_conj_symm,LinearIsometry.inner_map_map]
    ring
  change ‖⟪W z,no (v i) Y-W (no (u i) X)⟫_ℂ‖ ≤ _
  rw [eq]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add le_rfl ?_)) ?_)
  · rw [norm_mul,side z (u i)]
    exact mul_le_mul_of_nonneg_right (p.outside s l i) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (p.compress _ _) (norm_nonneg _)

/-- Applying each later no in reverse order controls
    the effect of accumulated errors on a particular final direction. -/
theorem reverse (l : List ι) (z : H) :
    ‖⟪W z,path v l y-W (path u l x)⟫_ℂ‖ ≤
      (1+variation v l y)*(κ^2*‖z‖) + (5+2*K)*κ^2 * variation u l.reverse z := by
  induction l using List.reverseRecOn generalizing z with
  | nil => simpa [path,variation] using s.compress z
  | append_singleton l i ih =>
    rw [move,move,path,path,path,path,splitVariation,variation,variation,
      List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,variation]
    refine (p.reverseOne s l i z).trans ?_
    have q := ih (no (u i) z)
    have r := variationPos v l y
    have a := mul_le_mul_of_nonneg_left (drop (p.ideal i) z)
      (show 0 ≤ (1+variation v l y)*κ^2 by positivity)
    linarith only [a,q]

theorem compressed (l : List ι) (m : l.length*κ ≤ 1) (z : H) :
    ‖⟪W z,path v l y-W (path u l x)⟫_ℂ‖ ≤ (2+7*K+2*K^2)*κ^2*‖z‖ := by
  have b := p.budget
  have p1 := mul_le_mul_of_nonneg_right (p.otherLength s l m)
    (show 0 ≤ κ^2*‖z‖ by positivity)
  have p2 := mul_le_mul_of_nonneg_left (p.length l.reverse z)
    (show 0 ≤ (5+2*K)*κ^2 by positivity)
  linarith only [p.reverse s l z,p1,p2]

end Comparison

end ModularTime.Depth


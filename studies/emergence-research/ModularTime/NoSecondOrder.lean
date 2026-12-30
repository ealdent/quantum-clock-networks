import ModularTime.NoReverse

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

theorem fine (l : List ι) (m : l.length*κ ≤ 1) (i : ι) :
    ‖⟪v i,path v l y⟫_ℂ-⟪u i,path u l x⟫_ℂ‖ ≤ (7+9*K+2*K^2)*κ^2 := by
  have a := p.compressed s l m (u i)
  rw [p.ideal i,mul_one] at a
  rw [show ⟪v i,path v l y⟫_ℂ-⟪u i,path u l x⟫_ℂ =
      ⟪v i-W (u i),path v l y⟫_ℂ + ⟪W (u i),path v l y-W (path u l x)⟫_ℂ by
        rw [inner_sub_left,inner_sub_right,LinearIsometry.inner_map_map];ring]
  exact (norm_add_le _ _).trans (by linarith only [a,p.outside s l i])

omit p s in
private theorem last (u : ι → H) (v : ι → G) (l : List ι) (i : ι) (x : H) (y : G) :
    emitted u v (l++[i]) x y = emitted u v l x y +
      ‖⟪v i,path v l y⟫_ℂ-⟪u i,path u l x⟫_ℂ‖^2 := by
  induction l generalizing x y <;> simp_all [emitted,path,add_assoc]

theorem outputs (l : List ι) (m : l.length*κ ≤ 1) :
    emitted u v l x y ≤ l.length * ((7+9*K+2*K^2)*κ^2)^2 := by
  induction l using List.reverseRecOn with
  | nil => simp [emitted]
  | append_singleton l i ih =>
    rw [List.length_append,List.length_singleton] at m
    push_cast at m
    have m' : l.length*κ ≤ 1 := by linarith [p.pos]
    rw [last,List.length_append,List.length_singleton]
    push_cast
    linarith only [ih m',pow_le_pow_left₀ (norm_nonneg _) (p.fine s l m' i) 2]

theorem remaining (l : List ι) (m : l.length*κ ≤ 1) :
    |‖path v l y‖^2-‖path u l x‖^2| ≤ (8+18*K+5*K^2)*κ^2 := by
  have a := p.compressed s l m (path u l x)
  have b := p.compare s l
  have d := shorter p.ideal l x
  rw [s.one] at d
  have c := p.budget
  let D := path v l y - W (path u l x)
  have t := mul_le_mul_of_nonneg_left d
    (show 0 ≤ (2+7*K+2*K^2)*κ^2 by positivity)
  have h := (Complex.abs_re_le_norm ⟪W (path u l x),D⟫_ℂ).trans a
  have r := norm_add_sq (𝕜 := ℂ) (W (path u l x)) D
  rw [show W (path u l x)+D = path v l y by unfold D;abel,W.norm_map,RCLike.re_to_complex] at r
  have j : ‖D‖^2 ≤ ((2+K)*κ)^2 := pow_le_pow_left₀ (norm_nonneg _) b 2
  rw [abs_le] at h ⊢
  constructor <;> linarith only [j,r,h,t,sq_nonneg ‖D‖]

end Comparison

end ModularTime.Depth


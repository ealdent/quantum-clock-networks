import ModularTime.NoLong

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

theorem outside (l : List ι) (i : ι) :
    ‖⟪v i-W (u i),path v l y⟫_ℂ‖ ≤ (5+2*K)*κ^2 := by
  have f : ‖v i-W (u i)‖ ≤ 2*κ := by
    have g := p.extra (u i)
    rw [p.ideal i,mul_one] at g
    have q := p.near i
    rw [norm_sub_rev] at q
    exact (norm_sub_le_norm_sub_add_norm_sub _ (J (u i)) _).trans (by linarith)
  have z := norm_inner_le_norm (𝕜 := ℂ) (v i-W (u i)) (path v l y-W (path u l x))
  have b := p.pos
  have z' := z.trans (mul_le_mul f (p.compare s l) (norm_nonneg _) (by positivity))
  rw [inner_sub_right] at z'
  have t := p.compress i (path u l x)
  rw [side] at t
  have g := shorter p.ideal l x
  rw [s.one] at g
  refine (norm_le_norm_sub_add _ ⟪v i-W (u i),W (path u l x)⟫_ℂ).trans ?_
  linarith [mul_le_mul_of_nonneg_left g (sq_nonneg κ)]

theorem rough (l : List ι) (i : ι) :
    ‖⟪v i,path v l y⟫_ℂ-⟪u i,path u l x⟫_ℂ‖ ≤ (1+K)*κ := by
  have b := p.budget
  have a := p.pos
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [p.first i (path u l x) (path v l y), p.price s l, emittedPos u v l x y,
    sq_nonneg ‖no (v i) (path v l y-J (path u l x))‖]

private theorem drift (l : List ι) :
    variation v l y ≤ variation u l x + l.length*((1+K)*κ) := by
  induction l using List.reverseRecOn with
  | nil => simp [variation]
  | append_singleton l i ih =>
    have h := p.rough s l i
    have k := norm_le_norm_sub_add ⟪v i,path v l y⟫_ℂ ⟪u i,path u l x⟫_ℂ
    rw [splitVariation,splitVariation,variation,variation,variation,variation,
      List.length_append,List.length_singleton]
    push_cast;linarith

theorem otherLength (l : List ι) (m : l.length*κ ≤ 1) : variation v l y ≤ 1+2*K := by
  have r := p.length l x
  rw [s.one,mul_one] at r
  have := p.budget
  linarith [p.drift s l,mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 1+K)]

end Comparison

end ModularTime.Depth


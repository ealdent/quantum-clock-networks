import ModularTime.NoStack

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {u : ι → H} {v : ι → G} {J : H →ₗ[ℂ] G} {W : H →ₗᵢ[ℂ] G}
  {K κ : ℝ} {x : H} {y : G}

structure Comparison (u : ι → H) (v : ι → G) (J : H →ₗ[ℂ] G) (W : H →ₗᵢ[ℂ] G)
    (K κ : ℝ)  : Prop extends Link u v J κ where
  budget : 0 ≤ K
  length : ∀ l x, variation u l x ≤ K*‖x‖
  extra : ∀ x, ‖J x - W x‖ ≤ κ*‖x‖
  compress : ∀ i z, ‖⟪W z,v i-W (u i)⟫_ℂ‖ ≤ κ^2*‖z‖

structure Start (J : H →ₗ[ℂ] G) (W : H →ₗᵢ[ℂ] G) (κ : ℝ) (x : H) (y : G) : Prop where
  one : ‖x‖ = 1
  initial : ‖y-J x‖ ≤ κ
  compress : ∀ z, ‖⟪W z,y-W x⟫_ℂ‖ ≤ κ^2*‖z‖

namespace Comparison
variable (p : Comparison u v J W K κ) (s : Start J W κ x y)
include p s

theorem price (l : List ι) :
    emitted u v l x y + ‖path v l y-J (path u l x)‖^2 ≤ ((1+K)*κ)^2 := by
  refine (p.stack l x y).trans ?_
  have t := p.length l x
  rw [s.one,mul_one] at t
  have h := p.pos
  have m := variationPos u l x
  exact pow_le_pow_left₀ (by positivity)
    (by linarith [s.initial,mul_le_mul_of_nonneg_left t h]) 2

theorem compare (l : List ι) :
    ‖path v l y - W (path u l x)‖ ≤ (2+K)*κ := by
  have b := p.budget
  have a := p.pos
  have c : ‖path v l y-J (path u l x)‖ ≤ (1+K)*κ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith [p.price s l,emittedPos u v l x y]
  have m := p.extra (path u l x)
  have g := shorter p.ideal l x
  rw [s.one] at g
  apply (norm_sub_le_norm_sub_add_norm_sub _ (J (path u l x)) _).trans
  linarith [mul_le_mul_of_nonneg_left g a]

theorem long (l : List ι) : hellinger u v l x y ≤ 2 * ((2+K)*κ)^2 := by
  have b := p.budget
  have a := p.pos
  have g : |‖path v l y‖-‖path u l x‖| ≤ (2+K)*κ := by
    rw [← W.norm_map (path u l x)]
    exact (abs_norm_sub_norm_le _ _).trans (p.compare s l)
  have k := pow_le_pow_left₀ (abs_nonneg _) g 2
  rw [sq_abs] at k
  have r : (1+K)*κ ≤ (2+K)*κ := by linarith
  refine (hellingerBound _ _ _ _ _).trans ?_
  linarith [pow_le_pow_left₀ (by positivity) r 2,p.price s l,
    sq_nonneg ‖path v l y-J (path u l x)‖]

end Comparison

end ModularTime.Depth


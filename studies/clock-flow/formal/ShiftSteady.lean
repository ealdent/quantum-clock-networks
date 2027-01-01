import ClockFlow.ShiftMixture
import ClockFlow.CompareVariance

/-! The disagreement can be certain even with both average states
unchanged. A static measurement of the same ensemble has that very score. -/
noncomputable section
namespace ClockFlow.Shifts
open Matrix Finset Conserving Repeat
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

theorem swap_reverse (i j : Bool × Bool) :
    Conserving.swap i j=Conserving.swap j i := by
  unfold Conserving.swap
  rw [Equiv.swap_comm]

theorem upper_sure : disagree question first upper=1 := by
  have h : question=symmetric (false,false) (true,true) := by
    rw [question,symmetric,symmetric,swap_reverse (true,true)]
  rw [h,first,upper,half_gap]
  norm_num [left,phase,level,Complex.exp_pi_mul_I]

theorem preserves_mix :
    Commute (Conserving.swap (true,true) (false,false)) (input+upper) := by
  let V := Conserving.swap (true,true) (false,false)
  have x : V*input=single (true,true) (false,false) 1 := exchange_ray _ _
  have y : V*upper=single (false,false) (true,true) 1 := by
    rw [show V=Conserving.swap (false,false) (true,true) from swap_reverse _ _]
    exact exchange_ray _ _
  have h : Vᴴ=V := swap_adj _ _
  have u : (input+upper)ᴴ=input+upper := by
    rw [conjTranspose_add,show inputᴴ=input from (ray_density _).1.isHermitian,
      show upperᴴ=upper from (ray_density _).1.isHermitian]
  have g : (V*(input+upper))ᴴ=V*(input+upper) := by
    rw [Matrix.mul_add,x,y,conjTranspose_add]
    simp [add_comm]
  rw [conjTranspose_mul,h,u] at g
  exact g.symm

theorem mix_quiet : ignored question mixture=mixture := by
  rw [undisturbed (show IsStarProjection question from symmetric_sharp _ _)]
  exact (((Commute.one_left _).add_left preserves_mix).smul_left (1/2:ℂ)).smul_right (1/2:ℝ)

theorem mix_sure : disagree question first mixture=1 := by
  obtain ⟨F,_,_,_,a,k⟩ := one_static
  have m : Answer.dot upper F=1 :=
    (k _ (ray_density _).1.nonneg).trans upper_sure
  rw [← k _ mix_density.1.nonneg,mixture,Answer.dot_scale,Answer.dot_symm,
    Recall.add_score,Answer.dot_symm F,Answer.dot_symm F,a,m]
  norm_num

end ClockFlow.Shifts

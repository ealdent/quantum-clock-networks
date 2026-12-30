import ModularTime.TwoCopies

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {J : H → H → K}

def accepted (J : H → H → K) (S : Set H) :=
  closure ((Submodule.span ℂ ((fun h => J h h) '' S)) : Set K)

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
theorem vanishes {w ξ : K} {S : Set H}
    (g : ∀ t ∈ S, ⟪w,J t t⟫_ℂ = 0) (a : ξ ∈ accepted J S) :
    ⟪w,ξ⟫_ℂ = 0 := by
  apply closure_minimal (t := {x : K | ⟪w,x⟫_ℂ = 0}) _ (isClosed_eq (by fun_prop) continuous_const) a
  intro y b
  change ⟪w,y⟫_ℂ = 0
  change y ∈ Submodule.span ℂ ((fun h => J h h) '' S) at b
  induction b using Submodule.span_induction with
  | mem x v => obtain ⟨t,m,rfl⟩ := v; exact g t m
  | zero => simp
  | add x y _ _ u v => rw [inner_add_right,u,v,zero_add]
  | smul c x _ u => rw [inner_smul_right,u,mul_zero]

open ContinuousLinearMap

variable [CompleteSpace H]

def splitTest (J : H → H → K) (M : H →L[ℂ] H) (x y : H) :=
  (J (adjoint M y) x-J (adjoint M x) y)+(J x (adjoint M y)-J y (adjoint M x))

theorem copies.size (h : copies J) {x y : H} (a : ⟪x,y⟫_ℂ = 0) (M : H →L[ℂ] H) :
    ‖splitTest J M x y‖^2 ≤ 8*‖M‖^2*‖x‖^2*‖y‖^2 := by
  unfold splitTest
  have p := h.norm_pair a (adjoint M)
  have q := h.swap.norm_pair a (adjoint M)
  rw [adjoint.norm_map] at p q
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  linarith [sq_nonneg (‖J (adjoint M y) x-J (adjoint M x) y‖-
    ‖J x (adjoint M y)-J y (adjoint M x)‖)]

theorem copies.testing (h : copies J) (x y f : H) (M : H →L[ℂ] H) :
    ⟪splitTest J M x y,J f f⟫_ℂ =
      2*(⟪y,M f⟫_ℂ*⟪x,f⟫_ℂ-⟪x,M f⟫_ℂ*⟪y,f⟫_ℂ) := by
  unfold copies at h
  simp only [splitTest,inner_add_left,inner_sub_left,h,adjoint_inner_left]
  ring

end ModularTime.Comparison.Noise
end

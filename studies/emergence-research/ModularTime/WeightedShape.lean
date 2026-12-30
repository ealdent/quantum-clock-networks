import ModularTime.ScaleAtom

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Frame
variable [CompleteSpace H] (C : Frame H) {z w : ℂ}

theorem parallel_part {x : H} (a : ‖z‖ < 1) (w : ⟪x,C.leg z x⟫_ℂ = 0) :
    ‖⟪atten C.g (factor z) x,atten C.g (factor z) (C.augmented z x)⟫_ℂ‖^2 =
      (factor z^2*‖⟪C.g,x⟫_ℂ‖^2)*(‖C.mismatch z x‖^2/(1+odds z)) := by
  have e := (C.acts (member.mpr a.le)).2.1 x
  have m : ⟪atten C.g (factor z) x,atten C.g (factor z) (C.augmented z x)⟫_ℂ =
      (factor z:ℂ)^2*conj ⟪C.g,x⟫_ℂ*(phase z*C.mismatch z x) := by
    rw [atten_pair C.ground,C.formula,inner_add_right,inner_smul_right,w,inner_add_right,
      inner_smul_right,e,C.ground,inner_conj_symm]
    ring
  rw [m,norm_mul,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ factor z from Real.sqrt_nonneg _),
    RCLike.norm_conj,norm_mul,unit_phase a,one_mul,factor_sq a]
  ring

theorem aligned_loss {x : H} (a : ‖z‖ < 1) (w : ⟪x,C.leg z x⟫_ℂ = 0) (e : ‖x‖ = 1) :
    (1-prob C.g x)*missed x (C.expRay z)+
      factor z^2*prob C.g x*‖C.leg z x‖^2 =
    ‖atten C.g (factor z) (C.augmented z x)‖^2*‖atten C.g (factor z) x‖^2-
      ‖⟪atten C.g (factor z) x,atten C.g (factor z) (C.augmented z x)⟫_ℂ‖^2 := by
  rw [C.weighted_norm a,C.parallel_part a w,atten_sq C.ground,e,one_pow,C.errors a e,prob]
  ring

end Frame

end ModularTime.Comparison.Noise
end

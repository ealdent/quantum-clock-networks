import ClockFlow.TomitaNorm
import Mathlib.Tactic.Module

/-! Derive the real form and the half-power graph identity using
only the conjugation symmetry JRJ=R⁻¹ of the quarter power R. -/
noncomputable section
namespace ClockFlow.Ratio
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A B T R : E →L[ℂ] E} {U V : E ≃ₗᵢ[ℂ] E}
  {Γ : E → E → Prop} {x y h k z : E} {c : ℝ}

open Complex

theorem plus (d : SelfDual Γ) (p : Γ x y) (q : Γ h k) : Γ (x+h) (y+k) := by
  apply (d _ _).mpr
  intro a b r
  rw [inner_add_left,inner_add_left,(d _ _).mp p _ _ r,(d _ _).mp q _ _ r]

theorem times (d : SelfDual Γ) (p : Γ x y) (z : ℂ) : Γ (z • x) (z • y) := by
  apply (d _ _).mpr
  intro a b r
  rw [inner_smul_left,inner_smul_left,(d _ _).mp p _ _ r]

structure Modular (Γ : E → E → Prop) (J : E ≃ₗᵢ[ℝ] E) where
  dual : SelfDual Γ
  inv : ∀ x, J (J x)=x
  anti : ∀ x, J (I • x)=(-I) • J x
  rev : ∀ x y, Γ x y → Γ (J y) (J x)

namespace Modular
variable {J : E ≃ₗᵢ[ℝ] E}

theorem part (j : Modular Γ J) (m : Γ x y) (n : Γ y z) :
    (1/2:ℂ) • (x+J z) ∈ region Γ J := by
  refine ⟨_,times j.dual (plus j.dual m (j.rev _ _ n)) (1/2),?_⟩
  rw [show (1/2:ℂ) = ↑(1/2:ℝ) by norm_num,Complex.coe_smul,map_smul,map_add,
    j.inv,add_comm (J y)]

theorem characterize (j : Modular Γ J) : Tomita Γ J := by
  intro x r
  constructor
  · rintro ⟨z,⟨y,m,n⟩,rfl⟩
    refine ⟨_,j.part m n,_,j.part (times j.dual m (-I)) (times j.dual n (-I)),?_,?_⟩
    · rw [neg_smul (I:ℂ) z,map_neg,j.anti,neg_smul (I:ℂ) (J z),neg_neg,neg_smul (I:ℂ) x,
        smul_comm I (1/2:ℂ),smul_add I,smul_neg,smul_smul,smul_smul,I_mul_I,
        neg_one_smul,neg_one_smul]
      module
    rw [neg_smul (I:ℂ) z,map_neg,j.anti,neg_smul (I:ℂ) (J z),neg_neg,neg_smul (I:ℂ) x,
      smul_comm I (1/2:ℂ),smul_add I,smul_neg,smul_smul,smul_smul,I_mul_I,
      neg_one_smul,neg_one_smul]
    convert J.norm_map z using 2
    module
  rintro ⟨a,⟨u,v,f⟩,b,⟨p,q,w⟩,rfl,rfl⟩
  have m := j.rev _ _ v
  have n := j.rev _ _ q
  rw [f] at m
  rw [w] at n
  refine ⟨_,⟨_,plus j.dual v (times j.dual q I),plus j.dual m (times j.dual n I)⟩,?_⟩
  rw [← J.norm_map (a-I • b),map_sub,j.anti,neg_smul,sub_neg_eq_add]

end Modular
end ClockFlow.Ratio

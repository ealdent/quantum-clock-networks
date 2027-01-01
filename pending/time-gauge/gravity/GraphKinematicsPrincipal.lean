import GraphKinematicsFibre

/-! # The order-two Einstein contribution in the contracted potential -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate
namespace Curvature
abbrev Matrix := ADM.Tensor ℂ
abbrev Frame := ADM.Metric Fibre.frozen

variable (g : Frame)

/-- Metric Hessian T ⊗ H, with the two derivative indices in H.
For a plane wave take H = k ⊗ k and put the minus sign in front. -/
def ricci (T H : Matrix) : Matrix :=
  (1/2:ℂ) • (act H (act g.b T) + act T (act g.b H) -
    pair g.b H • T - pair g.b T • H)

def schouten (D : Matrix) : Matrix := D - ((1/4:ℂ)*pair g.b D) • g.q

def principal (T : Matrix) : Matrix →ₗ[ℂ] Matrix where
  toFun H := schouten g (ricci g T H)
  map_add' A B := by
    have h : ricci g T (A+B) = ricci g T A + ricci g T B := by
      unfold ricci
      rw [add_act,act_add,act_add,pair_add,add_smul,smul_add (pair g.b T)]
      module
    rw [h]
    simp only [schouten,pair_add,mul_add,add_smul]
    abel
  map_smul' a A := by
    have h : ricci g T (a • A) = a • ricci g T A := by
      unfold ricci
      rw [scale_act,act_scale,act_scale,pair_mul]
      module
    rw [h]
    simp only [schouten,pair_mul,RingHom.id_apply]
    module

/-- The given D is the leading Ricci tensor. This covector is the
principal part of the metric gradient of minus integrated vR. -/
def density (M : ℂ) (D : Matrix) : Symbol.Field ℂ :=
  ((M*g.v) • (both g.b D - ((1/2:ℂ)*pair g.b D) • g.b),0)

theorem kinetic (M N : ℂ) (D : Matrix) :
    Symbol.A g N (density g M D) = ((N*M) • schouten g D,0) := by
  have he : both g.b g.q = g.b := by
    rw [both_act,sym_transpose g.sb,←act_assoc,g.inverse,delta_act]
  have ht : pair g.q (both g.b D) = pair g.b D := by
    rw [pair_both _ _ _ g.sb,he,pair_comm]
  rw [Symbol.A_eq]
  apply Prod.ext
  · funext i j
    simp only [density,Symbol.K,both_mul,both_sub,both_cancel _ _ g.reverse,
      g.lower_inverse,pair_mul,pair_sub,ht,g.trace_dim,
      Pi.smul_apply,Pi.sub_apply,smul_eq_mul,show half ℂ=(1/2:ℂ) by norm_num [half],schouten]
    linear_combination (N*M*(D i j - pair g.b D*g.q i j/4))*g.volume
  · simp [density]

/-- The principal symbol averaged at the metric Hessian is an
isomorphism on all six entries. -/
theorem isotropic (T : Matrix) : principal g T g.q = (-1/2:ℂ) • T := by
  have hd : pair g.b g.q = 3 := by rw [pair_comm,g.trace_dim]
  have he : ricci g T g.q = (-1/2:ℂ) • (T + pair g.b T • g.q) := by
    rw [ricci,←act_assoc,g.reverse,delta_act,g.inverse,act_delta,hd]
    module
  change schouten g (ricci g T g.q) = _
  rw [he,schouten,pair_mul,pair_add,pair_mul,hd]
  module

end Curvature
#print axioms Curvature.kinetic
#print axioms Curvature.isotropic
end ADM.GraphKinematics

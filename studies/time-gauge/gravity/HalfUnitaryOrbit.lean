import HalfFock

/-! # Extending covariant matrix coefficients from the polynomial core -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace UniformSpace
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

abbrev Unitary := Space ≃ₗᵢ[ℂ] Space

theorem test_ext {x y : Space} (h : ∀ p, ⟪embed p,x⟫_ℂ = ⟪embed p,y⟫_ℂ) : x = y := by
  apply ext_inner_left ℂ
  intro v
  exact embed_dense.induction_on v
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) h

structure Orbit where
  act : R → P →ₗ[ℂ] Space
  start : ∀ p, act 0 p = embed p
  cross : ∀ f g p q, ⟪act f p,act g q⟫_ℂ = ⟪embed p,act (g-f) q⟫_ℂ

namespace Orbit
variable (A : Orbit)

private def core (f : R) : Carrier →ₗᵢ[ℂ] Space where
  toLinearMap := (A.act f).comp lift.symm.toLinearMap
  norm_map' x := by
    let p := lift.symm x
    change ‖A.act f p‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),A.cross,sub_self,A.start,embed_inner]
    rfl

private theorem dense_into : DenseRange into := Completion.denseRange_coe

def action (f : R) : Space →L[ℂ] Space :=
  (A.core f).toContinuousLinearMap.extend into.toContinuousLinearMap dense_into
    into.isometry.isUniformInducing

theorem action_embed (f : R) (p : P) : A.action f (embed p) = A.act f p :=
  ContinuousLinearMap.extend_eq (A.core f).toContinuousLinearMap into.toContinuousLinearMap
    dense_into into.isometry.isUniformInducing (lift p)

theorem cross_all (f g : R) (x y : Space) :
    ⟪A.action f x,A.action g y⟫_ℂ = ⟪x,A.action (g-f) y⟫_ℂ := by
  refine embed_dense.induction_on x (p:=fun v => ⟪A.action f v,A.action g y⟫_ℂ =
    ⟪v,A.action (g-f) y⟫_ℂ) (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  refine embed_dense.induction_on y (p:=fun v => ⟪A.action f (embed p),A.action g v⟫_ℂ =
    ⟪embed p,A.action (g-f) v⟫_ℂ) (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro q
  rw [action_embed,action_embed,action_embed,A.cross]

theorem action_zero (x : Space) : A.action 0 x = x := by
  refine embed_dense.induction_on x (isClosed_eq (A.action 0).continuous continuous_id) ?_
  intro p
  rw [A.action_embed,A.start]

theorem action_move (f : R) (x y : Space) : ⟪A.action f x,y⟫_ℂ = ⟪x,A.action (-f) y⟫_ℂ := by
  simpa only [A.action_zero,zero_sub] using A.cross_all f 0 x y

theorem action_add (f g : R) (x : Space) : A.action f (A.action g x) = A.action (f+g) x := by
  apply ext_inner_left ℂ
  intro y
  have h := A.cross_all (-f) g y x
  rw [A.action_move,neg_neg,sub_neg_eq_add,add_comm g f] at h
  exact h

private def iso (f : R) : Space →ₗᵢ[ℂ] Space where
  toLinearMap := (A.action f).toLinearMap
  norm_map' x := by
    change ‖A.action f x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),A.cross_all,sub_self,A.action_zero]

def unitary (f : R) : Unitary := LinearIsometryEquiv.ofSurjective (A.iso f) (by
  intro x
  refine ⟨A.action (-f) x,?_⟩
  change A.action f (A.action (-f) x) = x
  rw [action_add,add_neg_cancel,action_zero])

theorem unitary_embed (f : R) (p : P) : A.unitary f (embed p) = A.act f p :=
  A.action_embed f p

theorem zero (x : Space) : A.unitary 0 x = x := A.action_zero x

theorem add (f g : R) (x : Space) : A.unitary f (A.unitary g x) = A.unitary (f+g) x :=
  A.action_add f g x

theorem move (f : R) (x y : Space) : ⟪A.unitary f x,y⟫_ℂ = ⟪x,A.unitary (-f) y⟫_ℂ :=
  A.action_move f x y

#print axioms unitary
#print axioms unitary_embed
#print axioms add
end Orbit
end ADM.Quantum.HalfFock

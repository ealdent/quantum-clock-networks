import SplitCovarianceMetric

/-! # Moving a sharp volume sends the entire embedded sector to an orthogonal subspace -/
noncomputable section
namespace ADM.Split.Finite.GNS
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Moment (V variance avg_strict)
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G : R → H ≃ₗᵢ[ℂ] H} {ρ ν : Volume} {E L : K →ₗᵢ[ℂ] H}

def Contains (G : R → H ≃ₗᵢ[ℂ] H) (ρ : Volume) (E : K →ₗᵢ[ℂ] H) : Prop :=
  ∀ f x, G f (E x) = E (clockStep ρ f x)

theorem Contains.adjoint (h : Contains G ρ E) (f : R) (x : H) :
    E.toContinuousLinearMap.adjoint (G f x) =
      clockStep ρ f (E.toContinuousLinearMap.adjoint x) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨w,rfl⟩ := (clockStep ρ f).surjective y
  rw [ContinuousLinearMap.adjoint_inner_right,LinearIsometryEquiv.inner_map_map,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪E (clockStep ρ f w),G f x⟫_ℂ = ⟪E w,x⟫_ℂ
  rw [←h,LinearIsometryEquiv.inner_map_map]

theorem Contains.orthogonal (h : Contains G ρ E) (k : Contains G ν L)
    (hne : ν ≠ ρ) (x y : K) : ⟪L y,E x⟫_ℂ = 0 := by
  let A := L.toContinuousLinearMap.adjoint.comp E.toContinuousLinearMap
  have hz : A x = 0 := by
    by_contra hn
    apply hne
    apply (Coordinates.same_labels ρ ν).mp
    refine ⟨A,x,fun _ => 1,hn,fun _ => norm_one,fun f => ?_⟩

    rw [one_smul]
    change L.toContinuousLinearMap.adjoint (E (clockStep ρ f x)) =
      clockStep ν f (L.toContinuousLinearMap.adjoint (E x))
    rw [←h,k.adjoint]
  change ⟪L.toContinuousLinearMap y,E x⟫_ℂ = 0
  rw [←ContinuousLinearMap.adjoint_inner_right]
  change ⟪y,A x⟫_ℂ = 0
  rw [hz,inner_zero_right]

theorem Contains.escape (h : Contains G ρ E) (φ : Coordinates)
    (hne : ρ.val ≠ φ.J * φ.σ ρ.val)
    (U : H ≃ₗᵢ[ℂ] H)
    (z : R → ℂ) (hz' : ∀ f, ‖z f‖ = 1)
    (hu : ∀ f x, U (G f x) = z f • G (φ.lapse f) (U x)) (x y : K) :
    ⟪E y,U (E x)⟫_ℂ = 0 := by
  let A := E.toContinuousLinearMap.adjoint.comp
    (U.toLinearIsometry.toContinuousLinearMap.comp E.toContinuousLinearMap)
  have hz : A x = 0 := by
    by_contra hn
    apply hne
    apply (φ.weak_transport ρ ρ).mp
    refine ⟨A,x,z,hn,hz',fun f => ?_⟩
    rw [mul_assoc]
    change E.toContinuousLinearMap.adjoint (U (E (clockStep ρ f x))) =
      z f • clockStep ρ (φ.lapse f) (E.toContinuousLinearMap.adjoint (U (E x)))
    rw [←h,hu,map_smul,h.adjoint]
  change ⟪E.toContinuousLinearMap y,U (E x)⟫_ℂ = 0
  rw [←ContinuousLinearMap.adjoint_inner_right]
  change ⟪y,A x⟫_ℂ = 0
  rw [hz,inner_zero_right]

#print axioms Contains.adjoint
#print axioms Contains.orthogonal
#print axioms Contains.escape

end ADM.Split.Finite.GNS

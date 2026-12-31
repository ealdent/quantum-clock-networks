import HorizontalGaugePrimitive
import HorizontalGaugeLapse

/-! # Countably many individual average tests suffice on a cyclic domain

Only a small probe subspace D must be invariant under the primitive
averages. Its image under the one insertion need only be in the ambient
domain W of the symmetric Hamiltonian. Neither W nor H has to preserve D.
-/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded

namespace Primitive
open Slice.Pair

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D W : Submodule ℂ (State μ)}

def comm (H : W →ₗ[ℂ] State μ) (A : Op (State μ))
    (hd : D ≤ W) (ha : ∀ x : D, A x.val ∈ W) : D →ₗ[ℂ] State μ :=
  H.comp ((A.toLinearMap.comp D.subtype).codRestrict W ha) -
    A.toLinearMap.comp (H.comp (Submodule.inclusion hd))

theorem evaluate (H : W →ₗ[ℂ] State μ)
    (hH : ∀ x y : W, ⟪H x,y.val⟫_ℂ = ⟪x.val,H y⟫_ℂ)
    (A : Op (State μ)) (hs : IsSelfAdjoint A)
    (hd : D ≤ W) (ha : ∀ x : D, A x.val ∈ W) (x y : D) :
    (⟪comm H A hd ha x,y.val⟫_ℂ).re =
      (⟪A x.val,H (Submodule.inclusion hd y)⟫_ℂ).re -
      (⟪H (Submodule.inclusion hd x),A y.val⟫_ℂ).re := by
  let ax : W := ⟨A x.val,ha x⟩
  let j := Submodule.inclusion hd
  have h := hH ax (j y)
  have h₁ : ⟪A (H (j x)),y.val⟫_ℂ = ⟪H (j x),A y.val⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun f : Op (State μ) => ⟪H (j x),f y.val⟫_ℂ) hs
  change (⟪H ax - A (H (j x)),(j y).val⟫_ℂ).re = _
  rw [inner_sub_left,h]
  change (⟪A x.val,H (j y)⟫_ℂ - ⟪A (H (j x)),y.val⟫_ℂ).re = _
  rw [h₁,Complex.sub_re]

theorem skew (H : W →ₗ[ℂ] State μ)
    (hH : ∀ x y : W, ⟪H x,y.val⟫_ℂ = ⟪x.val,H y⟫_ℂ)
    (A : Op (State μ)) (hs : IsSelfAdjoint A)
    (hd : D ≤ W) (ha : ∀ x : D, A x.val ∈ W) :
    Skew (comm H A hd ha) := by
  intro x y
  rw [evaluate H hH A hs,evaluate H hH A hs]
  let j := Submodule.inclusion hd
  have hx : (⟪A x.val,H (j y)⟫_ℂ).re = (⟪H (j y),A x.val⟫_ℂ).re :=
    inner_re_symm (𝕜:=ℂ) (A x.val) (H (j y))
  have hy : (⟪A y.val,H (j x)⟫_ℂ).re = (⟪H (j x),A y.val⟫_ℂ).re :=
    inner_re_symm (𝕜:=ℂ) (A y.val) (H (j x))
  rw [hx,hy]
  ring

theorem no_primitive (e : Experiment μ) (H : W →ₗ[ℂ] State μ)
    (hH : ∀ x y : W, ⟪H x,y.val⟫_ℂ = ⟪x.val,H y⟫_ℂ)
    (A : Op (State μ)) (hs : IsSelfAdjoint A)
    (hd : D ≤ W) (ha : ∀ x : D, A x.val ∈ W)
    (v : D) (hv : v.val ≠ 0) :
    ¬ ∀ (k : ℕ) (i : Slot) (x : D), ∃ y : D,
      ActsOn x.val y.val (fun z => e.sample k z i) ∧
      2 * ((⟪H (Submodule.inclusion hd x),A y.val⟫_ℂ).re -
        (⟪A x.val,H (Submodule.inclusion hd y)⟫_ℂ).re) =
          -2 * (∫ z, e.velocity k z i * ‖x.val z‖^2 ∂μ) := by
  intro he
  apply no_slots e (skew H hH A hs hd ha) v hv
  intro k i
  constructor
  · intro x y
    exact (overlap_integrable x.val y.val).bdd_mul (e.rate k i).aestronglyMeasurable
      ⟨cap i.1,fun z => by rw [Real.norm_eq_abs]; exact (e.bound k z i).2⟩
  · intro x
    obtain ⟨y,hy,eq⟩ := he k i x
    refine ⟨y,hy,?_⟩
    rw [evaluate H hH A hs,overlap_self]
    linarith only [eq]

theorem no_local (m : MetricLaw μ) (s : Smoothing) (H : W →ₗ[ℂ] State μ)
    (hH : ∀ x y : W, ⟪H x,y.val⟫_ℂ = ⟪x.val,H y⟫_ℂ)
    (A : Op (State μ)) (hs : IsSelfAdjoint A)
    (hd : D ≤ W) (ha : ∀ x : D, A x.val ∈ W)
    (v : D) (hv : v.val ≠ 0) :
    ¬ ∀ (k : ℕ) (t : Kind) (y : V), y ∈ Patch.Stencil m.r m.x m.v →
      ∀ x : D, ∃ w : D,
      ActsOn x.val w.val (fun z => s.measure k (m.d z) (m.f z) (t,y)) ∧
      2 * ((⟪H (Submodule.inclusion hd x),A w.val⟫_ℂ).re -
        (⟪A x.val,H (Submodule.inclusion hd w)⟫_ℂ).re) =
          -2 * (∫ z, s.velocity k (m.d z) (m.f z) (t,y) * ‖x.val z‖^2 ∂μ) := by
  intro h
  apply no_primitive (Patch.chosen (m.experiment s)) H hH A hs hd ha v hv
  intro k i
  exact h k i.1 _ (Patch.select_mem m.r m.x m.v i.2)

#print axioms skew
#print axioms no_primitive
#print axioms no_local
end Primitive
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal

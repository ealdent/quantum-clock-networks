import SliceEndpointMean

/-! # Two-direction signed characteristic family -/
noncomputable section
namespace ADM.Slice.Signed
open Endpoint Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

structure Plane (Ω : Type) [TopologicalSpace Ω] [CompactSpace Ω] where
  r : C(Ω,ℝ)
  ne : ∀ ξ, r ξ ≠ 0
  c : (ℝ × ℝ) →L[ℝ] C(Ω,ℝ)
  M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] C(Ω,ℝ)
  symm : ∀ v w ξ, M v w ξ = M w v ξ
  pos : ∀ v, v ≠ 0 → ∀ ξ, 0 < M v v ξ

namespace Plane
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] (p : Plane Ω)

def Q (x : ℝ × ℝ) : C(Ω,ℝ) := (1 - p.c x)^2 - p.M x x

def d (x : ℝ × ℝ) : C(Ω,ℝ) :=
  ⟨fun ξ => p.r ξ * Real.sqrt (p.Q x ξ),by fun_prop⟩

def B (x v : ℝ × ℝ) : C(Ω,ℝ) := (1 - p.c x) * p.c v + p.M x v

/-- Pointwise formula. The positive patch of Q will guarantee continuity. -/
def H (x v w : ℝ × ℝ) (ξ : Ω) : ℝ :=
  (p.r ξ)^2 * (p.M v w ξ - p.c v ξ * p.c w ξ + p.B x v ξ * p.B x w ξ / p.Q x ξ)

theorem Q_apply (x : ℝ × ℝ) (ξ : Ω) :
    p.Q x ξ = (1 - p.c x ξ)^2 - p.M x x ξ := rfl

theorem d_apply (x : ℝ × ℝ) (ξ : Ω) :
    p.d x ξ = p.r ξ * Real.sqrt (p.Q x ξ) := rfl

theorem B_apply (x v : ℝ × ℝ) (ξ : Ω) :
    p.B x v ξ = (1 - p.c x ξ) * p.c v ξ + p.M x v ξ := rfl

def Law (m : Mean Ω) : Prop :=
  ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ (v w : ℝ × ℝ) (Y Z : C(Ω,ℝ)),
    (∀ ξ, Y ξ = p.H x v w ξ / p.d x ξ) → (∀ ξ, Z ξ = p.H x v w ξ) →
    m.avg (p.d x) * m.avg Y = m.avg Z

#print axioms Q_apply
#print axioms d_apply
#print axioms B_apply
end Plane
end ADM.Slice.Signed

import SliceTileCancel
import SliceBlock

/-! # A covariant family with locality of the physical matrix elements -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
open Pair LocalAction.Torus
open Reduction (Fixed)
open scoped InnerProduct Real
variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {G : ℝ → Op E} {J : E →ₗᵢ[ℂ] F} {T : X → F →ₗᵢ[ℂ] F}
  {A : ℝ → ℝ → X → Op F} {D M δ r t : ℝ} {x y : X}

/-- One fixed enlarged system for all resolutions, all events and every
physical input. The last condition compares full products between physical
states. It does not require the full operators to commute. -/
structure Realizes (J : E →ₗᵢ[ℂ] F) (T : X → F →ₗᵢ[ℂ] F)
    (A : ℝ → ℝ → X → Op F) (G : ℝ → Op E) (D M : ℝ) : Prop where
  width : 0 < D
  price : 0 < M
  zero : T 0 = LinearIsometry.id
  add : ∀ d e, T (d+e) = (T d).comp (T e)
  shift : ∀ v, Continuous (fun d => T d v)
  fixed : Fixed J T
  self : ∀ δ t x, IsSelfAdjoint (A δ t x)
  time : ∀ δ x, Continuous (fun t => A δ t x)
  covariant : ∀ δ t d x v, T d (A δ t x v) = A δ t (d+x) (T d v)
  bound : ∀ {δ}, 0 < δ → δ ≤ 1 → ∀ t x, ‖A δ t x‖ ≤ M/δ
  read : ∀ {δ t}, 0 < δ → δ ≤ 1 → |t| ≤ D → ∀ x, compress J (A δ t x) = G t
  cone : ∀ {δ r t x y}, 0 < δ → δ ≤ 1 → max δ |r-t| < chord x y →
    compress J (A δ r x * A δ t y - A δ t y * A δ r x) = 0

theorem Realizes.restrict (h : Realizes J T A G D M)
    {G' : ℝ → Op E} {D' : ℝ} (hd : 0 < D') (hle : D' ≤ D)
    (he : ∀ t, |t| ≤ D' → G t = G' t) :
    Realizes J T A G' D' M :=
  ⟨hd,h.price,h.zero,h.add,h.shift,h.fixed,h.self,h.time,h.covariant,h.bound,
    fun {_ _} hp hu ht x => (h.read hp hu (ht.trans hle) x).trans (he _ ht),h.cone⟩
#print axioms Realizes.restrict

end Mesh

end ADM.Slice

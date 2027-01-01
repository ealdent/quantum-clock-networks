import SliceSignedRestrict
import SliceSignedOrientation

/-! # Local ordered operator laws force a common sign in each character -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Endpoint (Mean q halfSq)
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable {p : Plane Ω} {b : Band Ω} {v : ℝ × ℝ}
open Pair ContinuousMeter
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (D : Readout Ω E) (S : Set C(Ω,ℝ))

/-- Only measured speeds on this small plane patch must belong to S. -/
def Plane.OpLaw (p : Plane Ω) : Prop :=
  ∀ᶠ x in 𝓝 (0:ℝ × ℝ), p.d x ∈ S ∧
    ∀ (v w : ℝ × ℝ) (Y W : C(Ω,ℝ)),
      (∀ ξ, Y ξ = p.H x v w ξ / p.d x ξ) → (∀ ξ, W ξ = p.H x v w ξ) →
      D.avg (p.d x) * D.avg Y = D.avg W

theorem Plane.scalar (hl : p.OpLaw D S)
    {φ : Op E →L[ℝ] ℝ} (h1 : φ 1 = 1)
    (hp : ∀ V : Op E, (∀ x : E, 0 ≤ (⟪x,V x⟫_ℂ).re) → 0 ≤ φ V)
    (hm : ∀ U ∈ Endpoint.readAlgebra D S, ∀ V : Op E,
      φ (U*V) = φ U * φ V ∧ φ (V*U) = φ V * φ U) :
    p.Law (Endpoint.asMean D h1 hp) := by
  filter_upwards [hl] with x hx v w Y W hY hW
  change φ (D.avg (p.d x)) * φ (D.avg Y) = φ (D.avg W)
  rw [← (hm _ (Endpoint.mem_readAlgebra D S hx.1) _).1,hx.2 v w _ _ hY hW]

theorem Restricts.read (h : Restricts p v b) (hl : p.OpLaw D S) :
    b.NormalReadings S ∧ b.Law D.avg := by
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • v) by fun_prop).tendsto 0
  constructor
  · apply (b.normalReadings_iff S).mpr
    filter_upwards [ht.eventually hl] with t hx
    rw [h.root]
    exact hx.1
  · filter_upwards [ht.eventually hl,ht.eventually p.Q_pos,b.row_exists] with t hx hq he
    obtain ⟨X,Y,W,r⟩ := he
    have hd : X = p.d (t • v) := (ContinuousMap.ext fun ξ => r.1 ξ :
        X = b.root t).trans (h.root t)
    refine ⟨X,Y,W,r,?_⟩
    rw [hd]
    exact hx.2 v v Y W
      (fun ξ => (r.2.1 ξ).trans (h.divided t ξ (hq ξ)).symm)
      (fun ξ => (r.2.2 ξ).trans (h.raised t ξ (hq ξ)).symm)
#print axioms Plane.scalar
#print axioms Restricts.read

end Signed

end ADM.Slice

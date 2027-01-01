import SliceReductionFixed

/-! # Exact neutral projection by the closed convex hull, without continuity of translations -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Reduction
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}

theorem Fixed.adjoint_shift (q : Fixed J T) (d : X) (z : F) :
    (J.toContinuousLinearMap†) (T d z) = (J.toContinuousLinearMap†) z := by
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right,adjoint_inner_right,LinearIsometry.coe_toContinuousLinearMap,
    ← q.stable d v,(T d).inner_map_map,q.stable]

theorem Fixed.hull (q : Fixed J T) {w : X → F} (hw : ∀ d z, T d (w z) = w (d+z)) :
    J ((J.toContinuousLinearMap†) (w 0)) ∈ closure (convexHull ℝ (range w)) := by
  obtain ⟨v,hv,hs⟩ := fixed_point hw
  obtain ⟨u,rfl⟩ := q.full v hs
  let P := J.toContinuousLinearMap†
  have h : range w ⊆ P ⁻¹' {P (w 0)} := by
    rintro _ ⟨x,rfl⟩
    change P (w x) = P (w 0)
    simpa only [hw,add_zero] using q.adjoint_shift x (w 0)
  have hc : Convex ℝ (P ⁻¹' {P (w 0)}) :=
    (convex_singleton _).linear_preimage P.toLinearMap
  have he : P (J u) = P (w 0) :=
    closure_minimal (convexHull_min h hc) (isClosed_singleton.preimage P.continuous) hv
  have hi : P ∘L J.toContinuousLinearMap = 1 :=
    J.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp J.norm_map
  change J (P (w 0)) ∈ _
  rw [← he,show P (J u) = u from DFunLike.congr_fun hi u]
  exact hv

variable {A : X → Op F}

theorem Moves.reduced (q : Fixed J T) (m : Moves J T A) (x y : X) :
    compress J (A x) = compress J (A y) := by
  ext v
  simpa only [m (x-y) y v,sub_add_cancel,compress_apply] using
    (q.adjoint_shift (x-y) (A y (J v)))
#print axioms Fixed.adjoint_shift
#print axioms Fixed.hull
#print axioms Moves.reduced

end Reduction

end ADM.Slice

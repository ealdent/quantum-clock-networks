import MovingGaugeForm

/-! # A bounded smeared transport measurement

The flow need not fix any spatial point. Only the smooth smearing moves
in norm. The state need only have a strong derivative. -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Slice Slice.GroupLaw Slice.Pair
variable {X E : Type} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {m : C(X,ℝ) →L[ℝ] Op E} {f : C(X,ℝ)} {x : E}

/-- The measurement m averages functions against the observed reference
density. τ(t) is f transported by the inverse spatial action and b its
forward directional derivative. Weight is the shift coefficient on x. -/
structure Smear (m : C(X,ℝ) →L[ℝ] Op E) (f : C(X,ℝ)) (x : E) where
  U : ℝ → Op E
  group : GroupLaw U
  τ : ℝ → C(X,ℝ)
  b : C(X,ℝ)
  start : τ 0 = f
  rate : HasDerivAt τ (-b) 0
  transport : ∀ t v, U t (m f v) = m (τ t) (U t v)
  v : E
  dv : HasDerivAt (fun t => U t x) v 0
  weight : E

namespace Smear

theorem derivative (d : Smear m f x) :
    HasDerivAt (fun t => d.U t (m f x)) (m f d.v - m d.b x) 0 := by
  let L := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).comp m
  have hd := (L.hasFDerivAt.comp_hasDerivAt 0 d.rate).clm_apply d.dv
  have he : L (-d.b) (d.U 0 x) + (L ∘ d.τ) 0 d.v = m f d.v - m d.b x := by
    change m (-d.b) (d.U 0 x) + m (d.τ 0) d.v = _
    rw [d.start,d.group.zero,ContinuousLinearMap.one_apply,map_neg,
      ContinuousLinearMap.neg_apply,add_comm,sub_eq_add_neg]
  rw [he] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t => d.transport t x)

/-- Skew ordered spatial form at (m(f)x,x). -/
def value (d : Smear m f x) : ℂ :=
  (⟪m f d.weight,d.v⟫_ℂ - ⟪deriv (fun t => d.U t (m f x)) 0,d.weight⟫_ℂ)/2

theorem real_value [CompleteSpace E] (d : Smear m f x) (ht : IsSelfAdjoint (m f)) :
    2*d.value.re = (⟪m d.b x,d.weight⟫_ℂ).re := by
  have hs : ⟪m f d.weight,d.v⟫_ℂ = ⟪d.weight,m f d.v⟫_ℂ := ht.isSymmetric _ _
  rw [value,d.derivative.deriv,hs,inner_sub_left,
    Complex.div_ofNat_re,Complex.sub_re,Complex.sub_re,
    ← inner_conj_symm (m f d.v) d.weight,Complex.conj_re]
  ring

theorem real_sum [CompleteSpace E] {ι : Type} [Fintype ι] (d : ι → Smear m f x)
    (ht : IsSelfAdjoint (m f)) :
    2*(∑ i, (d i).value).re = ∑ i, (⟪m (d i).b x,(d i).weight⟫_ℂ).re := by
  simp only [Complex.re_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (d i).real_value ht

end Smear

#print axioms Smear.derivative
#print axioms Smear.real_value
#print axioms Smear.real_sum
end ADM.MovingGauge

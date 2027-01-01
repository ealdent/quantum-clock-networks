import SliceKicks

/-! # Stability of the differentiable domain under a pulse -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open scoped Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U Z : ℝ → Op E} {Y V : Op E} {t r a : ℝ}
  {x w : E}

omit [CompleteSpace E] in
/-- At the instant in question, the comparison vector vanishes. This
differentiation uses joint continuity only, not a bounded generator. -/
theorem transport_zero (hu : Continuous (fun p : ℝ × E => U p.1 p.2))
    {v : ℝ → E} (hv : HasDerivAt v w t) (h0 : v t = 0) :
    HasDerivAt (fun s => U s (v s)) (U t w) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hl : Tendsto (fun r : ℝ => t + r) (𝓝[≠] 0) (𝓝 t) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x:=t)).add (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=0)
        (s:={0}ᶜ))))
  have h := hu.continuousAt.tendsto.comp (hl.prodMk_nhds hv.tendsto_slope_zero)
  simpa only [h0,map_zero,sub_zero,Function.comp_def,← Complex.coe_smul,map_smul] using h

omit [CompleteSpace E] in
/-- Differentiable vectors are stable under conjugated operators with
an operator-norm derivative. -/
theorem transport_domain (hu : Continuous (fun p : ℝ × E => U p.1 p.2))
    (hx : HasDerivAt (fun s => U s x) w t)
    (hi : ∀ s, U s * Z s = Y * U s) (hd : HasDerivAt Z V t) :
    HasDerivAt (fun s => U s (Z t x)) (Y w - U t (V x)) t := by
  have hv : HasDerivAt (fun s => Z s x - Z t x) (V x) t := by
    exact (((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t hd).sub_const (Z t x)
  have he := transport_zero hu hv (sub_self _)
  have hc : HasDerivAt (fun s => Y (U s x)) (Y w) t :=
    (Y.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hx
  have hr : (fun s => U s (Z t x)) =
      fun s => Y (U s x) - U s (Z s x - Z t x) := by
    funext s
    rw [map_sub,← ContinuousLinearMap.mul_apply (U s) (Z s),hi,ContinuousLinearMap.mul_apply,sub_sub_cancel]
  rw [hr]
  exact hc.sub he

/-- Translated tangent vector for a pulse of any strength or sign. -/
theorem kick_domain (hu : Continuous (fun p : ℝ × E => U p.1 p.2))
    (hx : HasDerivAt (fun s => U s x) w t)
    (hi : ∀ s, U s * Z s = Y * U s) (hd : HasDerivAt Z V t) (hc : Commute (Z t) V)
    (a : ℝ) :
    HasDerivAt (fun s => U s (kick a (Z t) x))
      (kick a Y (w - (Complex.I * (a:ℂ)) • U t (V x))) t := by
  have h := transport_domain hu hx (fun s => kick_intertwine a (hi s)) (kick_deriv a hd hc)
  rw [ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,
    kick_intertwine a (hi t),ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
    map_smul,← map_sub] at h
  exact h
#print axioms transport_zero
#print axioms transport_domain
#print axioms kick_domain

end ADM.Slice

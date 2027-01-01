import GowdyVolumePrimitiveInterval
import GowdyVolumePrimitiveTails

/-! # Hilbert-valued integration by parts on the entire line

For the global identity it suffices that the pairing and the sum of
the two terms are integrable. No separate global bounds on the terms
or assumed endpoint conditions are required.
-/
noncomputable section
namespace ADM.Gowdy.VolumePrimitive
open Filter Set MeasureTheory
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {u v h w : ℝ → E} {a b : ℝ}

omit [CompleteSpace E] [InnerProductSpace ℂ E] in
theorem intervals_of_local (hh : LocallyIntegrable h volume) (a b : ℝ) :
    IntervalIntegrable h volume a b :=
  ⟨(hh.integrableOn_isCompact (isCompact_Icc (a := a) (b := b))).mono_set Ioc_subset_Icc_self,
    (hh.integrableOn_isCompact (isCompact_Icc (a := b) (b := a))).mono_set Ioc_subset_Icc_self⟩

theorem whole_increments (hh : ∀ a b, IntervalIntegrable h volume a b)
    (hu : ∀ a b, u b - u a = ∫ t in a..b, h t)
    (hw : ∀ a b, IntervalIntegrable w volume a b)
    (hv : ∀ a b, v b - v a = ∫ t in a..b, w t)
    (hp : Integrable (fun t => ⟪u t,v t⟫_ℂ))
    (hs : Integrable (fun t => ⟪h t,v t⟫_ℂ + ⟪u t,w t⟫_ℂ)) :
    Tendsto (fun t => ⟪u t,v t⟫_ℂ) atBot (𝓝 0) ∧
    Tendsto (fun t => ⟪u t,v t⟫_ℂ) atTop (𝓝 0) ∧
    (∫ t, ⟪h t,v t⟫_ℂ + ⟪u t,w t⟫_ℂ) = 0 :=
  tails hp hs (fun a b => (increments hh hu hw hv a b).2)

theorem whole (hh : ∀ a b, IntervalIntegrable h volume a b)
    (hu : ∀ a b, u b - u a = ∫ t in a..b, h t)
    (hv : ∀ t, HasDerivAt v (w t) t) (hw : Continuous w)
    (hp : Integrable (fun t => ⟪u t,v t⟫_ℂ))
    (hs : Integrable (fun t => ⟪h t,v t⟫_ℂ + ⟪u t,w t⟫_ℂ)) :
    (∫ t, ⟪h t,v t⟫_ℂ + ⟪u t,w t⟫_ℂ) = 0 :=
  (tails hp hs (interval hh hu hv hw)).2.2

theorem whole_parts (hh : ∀ a b, IntervalIntegrable h volume a b)
    (hu : ∀ a b, u b - u a = ∫ t in a..b, h t)
    (hv : ∀ t, HasDerivAt v (w t) t) (hw : Continuous w)
    (hp : Integrable (fun t => ⟪u t,v t⟫_ℂ))
    (hl : Integrable (fun t => ⟪h t,v t⟫_ℂ)) (hr : Integrable (fun t => ⟪u t,w t⟫_ℂ)) :
    (∫ t, ⟪h t,v t⟫_ℂ) = -∫ t, ⟪u t,w t⟫_ℂ := by
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add hl hr]
  exact whole hh hu hv hw hp (hl.add hr)

#print axioms intervals_of_local
#print axioms whole_increments
#print axioms whole
#print axioms whole_parts

end ADM.Gowdy.VolumePrimitive

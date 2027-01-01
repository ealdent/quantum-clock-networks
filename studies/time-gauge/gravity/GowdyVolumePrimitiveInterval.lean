import GowdyVolumePrimitiveTriangle

/-! # Product rule for Hilbert-valued primitives on oriented intervals

The only assumptions on the first factor are interval integrability
of h and the increment law for u. The same increment law is sufficient
for the second factor. A continuously differentiable test is a special
case by the fundamental theorem of calculus.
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

private theorem oriented (hh : ∀ a b, IntervalIntegrable h volume a b)
    (hu : ∀ a b, u b - u a = ∫ t in a..b, h t)
    (hw : ∀ a b, IntervalIntegrable w volume a b)
    (hv : ∀ a b, v b - v a = ∫ t in a..b, w t)
    (hab : a ≤ b) :
    IntegrableOn (fun t => ⟪h t,v t⟫_ℂ + ⟪u t,w t⟫_ℂ) (Ioc a b) ∧
    ⟪u b,v b⟫_ℂ - ⟪u a,v a⟫_ℂ = ∫ t in Ioc a b, ⟪h t,v t⟫_ℂ + ⟪u t,w t⟫_ℂ := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hh a b)
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hw a b)
  obtain ⟨hl,hr,he⟩ := triangle hi hj
  have h₁ := Integrable.inner_const (𝕜 := ℂ) hi (v b)
  have h₂ := Integrable.const_inner (𝕜 := ℂ) (u a) hj
  have hd : EqOn (fun t =>
      (⟪h t,v b⟫_ℂ - ⟪h t,∫ s in Ioc t b, w s⟫_ℂ) +
      (⟪∫ s in Ioc a t, h s,w t⟫_ℂ + ⟪u a,w t⟫_ℂ))
      (fun t => ⟪h t,v t⟫_ℂ + ⟪u t,w t⟫_ℂ) (Ioc a b) := by
    intro t ht
    dsimp only
    rw [← intervalIntegral.integral_of_le ht.2,← hv,← intervalIntegral.integral_of_le ht.1.le,
      ← hu,inner_sub_left,inner_sub_right]
    abel
  refine ⟨IntegrableOn.congr_fun ((h₁.sub hl).add (hr.add h₂)) hd measurableSet_Ioc,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc hd,integral_add (h₁.sub' hl) (hr.add'' h₂),
    integral_sub h₁ hl,integral_add hr h₂,he,inner_integral_left hi,integral_inner hj,
    ← intervalIntegral.integral_of_le hab (f := h),← hu,
    ← intervalIntegral.integral_of_le hab (f := w),← hv,
    inner_sub_left,inner_sub_right]
  abel

theorem increments (hh : ∀ a b, IntervalIntegrable h volume a b)
    (hu : ∀ a b, u b - u a = ∫ t in a..b, h t)
    (hw : ∀ a b, IntervalIntegrable w volume a b)
    (hv : ∀ a b, v b - v a = ∫ t in a..b, w t) (a b : ℝ) :
    IntervalIntegrable (fun t => ⟪h t,v t⟫_ℂ + ⟪u t,w t⟫_ℂ) volume a b ∧
    ⟪u b,v b⟫_ℂ - ⟪u a,v a⟫_ℂ = ∫ t in a..b, ⟪h t,v t⟫_ℂ + ⟪u t,w t⟫_ℂ := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,intervalIntegral.integral_of_le hab]
    exact oriented hh hu hw hv hab
  obtain ⟨hi,he⟩ := oriented hh hu hw hv hba
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mpr hi).symm,?_⟩
  rw [intervalIntegral.integral_of_ge hba,← he,neg_sub]

theorem interval (hh : ∀ a b, IntervalIntegrable h volume a b)
    (hu : ∀ a b, u b - u a = ∫ t in a..b, h t)
    (hv : ∀ t, HasDerivAt v (w t) t) (hw : Continuous w) (a b : ℝ) :
    ⟪u b,v b⟫_ℂ - ⟪u a,v a⟫_ℂ = ∫ t in a..b, ⟪h t,v t⟫_ℂ + ⟪u t,w t⟫_ℂ := by
  have hd (c d : ℝ) : v d - v c = ∫ t in c..d, w t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hv t)
      (hw.intervalIntegrable c d)).symm
  exact (increments hh hu hw.intervalIntegrable hd a b).2

#print axioms increments
#print axioms interval

end ADM.Gowdy.VolumePrimitive

import ModularTime.AreaOrbitDiagonal

/-! Transfer from the integrated error on constant histories to that
on moving input vectors. L may already include the spectral cutoff,
the square root of the loss effect and an output functional. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Set MeasureTheory
set_option maxHeartbeats 1400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X V : ℝ → E} {L : ℝ → E →L[ℝ] ℝ} {C : E → ℝ} {b r : ℝ}

def applyTest (L : ℝ → E →L[ℝ] ℝ) (X : ℝ → E) (t u : ℝ) := L t (X u)

theorem fixed_to_field (hl : ∀ x, (∫ t, (L t x)^2 ∂unitMeasure) ≤ C x)
    (hi : squareField (applyTest L X))
    (hc : Integrable (fun u => C (X u)) unitMeasure) :
    fieldMass (applyTest L X) ≤ ∫ u, C (X u) ∂unitMeasure := by
  unfold squareField at hi
  apply integral_mono_ae hi.integral_prod_right hc
  filter_upwards with u
  exact hl (X u)

theorem moving_input [CompleteSpace E] (hb : 0 ≤ b) (hr : 0 < r)
    (hl : ∀ x, (∫ t, (L t x)^2 ∂unitMeasure) ≤ C x)
    (hv : Integrable V unitMeasure)
    (h : ∀ x ∈ Icc (0:ℝ) 1, (∫ s in Ioc 0 x, V s) = X x-X 0)
    (hi : squareField (applyTest L X)) (hj : squareField (applyTest L V))
    (hd : Integrable (fun t => L t (X t)^2) unitMeasure)
    (hc : Integrable (fun u => C (X u)) unitMeasure)
    (hw : Integrable (fun u => C (V u)) unitMeasure)
    (hx : (∫ u, C (X u) ∂unitMeasure) ≤ b)
    (hy : (∫ u, C (V u) ∂unitMeasure) ≤ b*r^2) :
    (∫ t, L t (X t)^2 ∂unitMeasure) ≤ b*(1+2*r) := by
  have h1 := (fixed_to_field hl hi hc).trans hx
  have h2 := (fixed_to_field hl hj hw).trans hy
  obtain ⟨k,hk,he⟩ := parameter hr
  have hm : ∀ᵐ t ∂unitMeasure, Primitive 1 (applyTest L X t) (applyTest L V t) :=
    Filter.Eventually.of_forall (fun t => test_primitive (L t) hv h)
  have hdg := (diagonal hk.le hm hi hj hd).trans
    (add_le_add h2 (mul_le_mul_of_nonneg_left h1 (sq_nonneg k)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (height_estimate hk hr he).2 hb)
  rw [height_eq hk he,← mul_div_assoc,le_div_iff₀ (freeSlope_pos hk)]
  unfold applyTest at hdg
  linarith only [hdg]

end ModularTime.Gowdy.Window

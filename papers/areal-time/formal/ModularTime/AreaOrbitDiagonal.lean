import ModularTime.AreaOrbitReflect

/-! Diagonal estimate for a family of tests depending on the hidden
mark. No regularity in the test label is needed beyond measurability
and the displayed square integrability. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Set MeasureTheory
set_option maxHeartbeats 1250000

abbrev unitMeasure : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
def fieldMass (F : ℝ → ℝ → ℝ) :=
  ∫ u, ∫ t, F t u^2 ∂unitMeasure ∂unitMeasure

def squareField (F : ℝ → ℝ → ℝ) :=
  Integrable (Function.uncurry (fun t u => F t u^2)) (unitMeasure.prod unitMeasure)

theorem diagonal {k : ℝ} (hk : 0 ≤ k) {F f : ℝ → ℝ → ℝ}
    (h : ∀ᵐ t ∂unitMeasure, Primitive 1 (F t) (f t))
    (hi : squareField F) (hj : squareField f)
    (hd : Integrable (fun t => F t t^2) unitMeasure) :
    freeSlope k 1*(∫ t, F t t^2 ∂unitMeasure) ≤ fieldMass f + k^2*fieldMass F := by
  unfold squareField at hi hj
  have h1 : Integrable (fun t => mass 1 (F t)) unitMeasure := hi.integral_prod_left
  have h2 : Integrable (fun t => mass 1 (f t)) unitMeasure := hj.integral_prod_left
  rw [fieldMass,fieldMass,← integral_integral_swap hj,← integral_integral_swap hi]
  change _ ≤ (∫ t, mass 1 (f t) ∂unitMeasure) + k^2*(∫ t, mass 1 (F t) ∂unitMeasure)
  rw [← integral_const_mul,← integral_const_mul,← integral_add h2 (h1.const_mul _)]
  apply integral_mono_ae (hd.const_mul _) (h2.add (h1.const_mul _))
  filter_upwards [h,hj.prod_right_ae,ae_restrict_mem (μ:=volume)
    (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht hti htu
  exact free_single hk (Ioc_subset_Icc_self htu) ht hti

theorem test_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X V : ℝ → E} (L : E →L[ℝ] ℝ) (hi : Integrable V unitMeasure)
    (h : ∀ x ∈ Icc (0:ℝ) 1, (∫ s in Ioc 0 x, V s) = X x-X 0) :
    Primitive 1 (fun u => L (X u)) (fun u => L (V u)) := by
  refine ⟨L.integrable_comp hi, fun x hx => ?_⟩
  have hv : IntegrableOn V (Ioc 0 x) :=
    IntegrableOn.mono_set hi (Ioc_subset_Ioc le_rfl hx.2)
  rw [L.integral_comp_comm hv,h x hx,map_sub]

end ModularTime.Gowdy.Window

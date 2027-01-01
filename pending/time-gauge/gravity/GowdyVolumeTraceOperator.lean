import GowdyVolumeTraceNorm

/-! # Norm derivative of the band-restricted event coefficient

The threshold dependence becomes norm differentiable after cutting off
the input band on both sides. The two cutoffs may have different radii. -/

noncomputable section
namespace ADM.Gowdy.VolumeTrace
open History MeasureTheory Set Filter ArealFourier ArealWindow
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 3200
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : ℝ} {x : Kin E}

/-- Bounded readout of an input after its band cutoff. -/
def output (R : ℝ) : Kin E →L[ℂ] Kin E :=
  fourier.toLinearIsometry.toContinuousLinearMap.comp (cut R)

theorem output_apply (R : ℝ) (x : Kin E) : output R x = fourier (cut R x) := rfl

/-- Half-line coefficient, with a bounded fibre observable. -/
def effect (R S : ℝ) (C : E →L[ℂ] E) (t : ℝ) : Kin E →L[ℂ] Kin E :=
  let P : Kin E →L[ℂ] Kin E := event (measurableSet_Iic (a := t))
  (ContinuousLinearMap.adjoint (P.comp (output R))).comp
    ((C.compLpL 2 volume).comp (P.comp (output S)))

/-- Candidate for the operator norm derivative. -/
def density (R S : ℝ) (C : E →L[ℂ] E) (t : ℝ) : Kin E →L[ℂ] Kin E :=
  (ContinuousLinearMap.adjoint (T R t)).comp (C.comp (T S t))

theorem effect_inner (R S : ℝ) (C : E →L[ℂ] E) (t : ℝ) (x y : Kin E) :
    ⟪x,effect R S C t y⟫_ℂ =
      ⟪event (measurableSet_Iic (a := t)) (fourier (cut R x)),
        C.compLp (event (measurableSet_Iic (a := t)) (fourier (cut S y)))⟫_ℂ := by
  simp only [effect,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem effect_integral (R S : ℝ) (C : E →L[ℂ] E) (t : ℝ) (x y : Kin E) :
    ⟪x,effect R S C t y⟫_ℂ =
      ∫ q in Iic t, ⟪T R q x,C (T S q y)⟫_ℂ := by
  rw [effect_inner,coefficient measurableSet_Iic (cut_band R x) (cut_band S y)]
  simp only [T_cut]

theorem density_inner (R S : ℝ) (C : E →L[ℂ] E) (t : ℝ) (x y : Kin E) :
    ⟪x,density R S C t y⟫_ℂ = ⟪T R t x,C (T S t y)⟫_ℂ := by
  rw [density,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

theorem density_continuous (R S : ℝ) (C : E →L[ℂ] E) :
    Continuous (density R S C) := by
  have ht := ContinuousLinearMap.adjoint.continuous.comp (T_operator_continuous (E := E) R)
  have hc : Continuous (fun _ : ℝ => C) := continuous_const
  have hs := hc.clm_comp (T_operator_continuous (E := E) S)
  exact ht.clm_comp hs

private theorem integral_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (L : F →L[ℝ] ℂ) {g : ℝ → F} (hg : Continuous g) (a b : ℝ) :
    (∫ q in a..b, L (g q)) = L (∫ q in a..b, g q) :=
  L.intervalIntegral_comp_comm (hg.intervalIntegrable a b)

private theorem derivative_of_sub {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : ℝ → F) {g : ℝ → F} (hg : Continuous g)
    (he : ∀ a b, f b - f a = ∫ q in a..b, g q) (c : ℝ) :
    HasDerivAt f (g c) c := by
  have h : HasDerivAt (fun t => ∫ q in (0:ℝ)..t, g q) (g c) c :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  convert h.add_const (f 0) using 1
  funext t
  exact sub_eq_iff_eq_add.mp (he 0 t)

theorem effect_sub (R S : ℝ) (C : E →L[ℂ] E) (a b : ℝ) :
    effect R S C b - effect R S C a = ∫ q in a..b, density R S C q := by
  ext1 y
  apply ext_inner_left ℂ
  intro x
  have hi : Integrable (fun q => ⟪T R q x,C (T S q y)⟫_ℂ) := by
    simpa only [T_cut] using T_integrable_pair (cut_band R x) (cut_band S y) C
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,effect_integral,effect_integral,
    intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  let L : (Kin E →L[ℂ] Kin E) →L[ℂ] ℂ :=
    (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ (Kin E) y)
  have he := integral_apply (L.restrictScalars ℝ) (g := density R S C)
    (density_continuous R S C) a b
  have hl (B : Kin E →L[ℂ] Kin E) : L.restrictScalars ℝ B = ⟪x,B y⟫_ℂ := rfl
  simp only [hl,density_inner] at he
  exact he

private theorem normed_smul (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContinuousSMul ℝ F := inferInstance

omit [CompleteSpace E] in
private theorem continuous_scalar : ContinuousSMul ℝ (Kin E →L[ℂ] Kin E) :=
  normed_smul (Kin E →L[ℂ] Kin E)

attribute [local instance] continuous_scalar

theorem effect_derivative (R S : ℝ) (C : E →L[ℂ] E) (c : ℝ) :
    HasDerivAt (effect R S C) (density R S C c) c :=
  derivative_of_sub (effect R S C) (g := density R S C) (density_continuous R S C)
    (effect_sub R S C) c

#print axioms output
#print axioms output_apply
#print axioms effect
#print axioms density
#print axioms effect_inner
#print axioms effect_integral
#print axioms density_inner
#print axioms density_continuous
#print axioms effect_sub
#print axioms effect_derivative

end ADM.Gowdy.VolumeTrace

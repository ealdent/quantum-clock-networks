import ModularTime.SineTest

namespace ModularTime.Orientation
open Real Set MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → ℝ} {d h : ℝ}

def spec (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) :=
  ∫ x, Complex.exp (↑(t*X x) * Complex.I) ∂μ

theorem spec_zero (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) :
    spec μ X 0 = 1 := by simp [spec]

theorem spec_norm (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (t : ℝ) :
    ‖spec μ X t‖ ≤ 1 := by
  unfold spec
  simpa using (norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => Complex.exp (↑(t*X x) * Complex.I))
    (C := 1) (Eventually.of_forall fun x => by simp [Complex.norm_exp]))

theorem spec_ok (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Measurable X) (t : ℝ) :
    Integrable (fun x => Complex.exp (↑(t*X x) * Complex.I)) μ :=
  Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun _ => by simp [Complex.norm_exp])

theorem spec_c (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Measurable X) :
    Continuous (spec μ X) := by
  apply continuous_of_dominated (bound := fun _ => 1)
  · intro x
    exact (spec_ok μ hx x).aestronglyMeasurable
  · intro t
    exact Eventually.of_forall fun _ => by simp [Complex.norm_exp]
  · exact integrable_const _
  · exact Eventually.of_forall fun _ => by fun_prop

theorem imaginary (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Measurable X) (t : ℝ) :
    (spec μ X t).im = ∫ x, sin (t*X x) ∂μ := by
  simpa only [spec,RCLike.im_to_complex,Complex.exp_ofReal_mul_I_im] using
    (integral_im (spec_ok μ hx t)).symm

theorem shift_spec (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (m t : ℝ) :
    spec μ (fun x => X x - m) t = Complex.exp (↑(-(t*m)) * Complex.I) * spec μ X t := by
  unfold spec
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem finite_mean (hx : Measurable X) (floor : 0 ≤ᶠ[ae μ] X)
    {C : ℝ} (c : 0 ≤ C) (hd : 0 < d)
    (slope : ∀ t ∈ Ioc 0 d, |(spec μ X t).im| ≤ C*t) :
    Integrable X μ := by
  refine (positive_fatou (g := fun h x => wave 0 h (X x)) (C := 2*C)
    (by positivity) hx.aestronglyMeasurable floor (fun x => by simpa using wave_limit 0 (X x))
    ?_).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hd)] with h a b
  have p : 0 < h := a
  have v := wave_avg μ hx 0 p
  refine ⟨v.1,?_,?_⟩
  · filter_upwards [floor] with x hxx
    change 0 ≤ X x at hxx
    change 0 ≤ wave 0 h (X x)
    unfold wave
    positivity
  · rw [v.2]
    simp only [tone,pow_zero,mul_one,Nat.zero_add,pow_one,← imaginary μ hx]
    have q : ‖∫ u in Ioc 0 h, (spec μ X u).im‖ ≤ C*h*h := by
      have z : ∀ᵐ u ∂volume.restrict (Ioc 0 h), ‖(spec μ X u).im‖ ≤ C*h := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs]
        exact (slope u ⟨hu.1,hu.2.trans b⟩).trans (mul_le_mul_of_nonneg_left hu.2 c)
      simpa [Measure.real,Real.volume_Ioc,p.le] using norm_integral_le_of_norm_le_const z
    rw [Real.norm_eq_abs] at q
    apply (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) q)
      (by positivity : 0 ≤ 2/h^2)).trans
    exact le_of_eq (by field_simp)

end
end ModularTime.Orientation

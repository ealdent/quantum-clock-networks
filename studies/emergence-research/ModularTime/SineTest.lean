import ModularTime.OddProbes

namespace ModularTime.Orientation
open Real Set MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → ℝ} {d h : ℝ}

theorem tone_ok (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hx : Measurable X) (k : ℕ) (h u : ℝ) :
    Integrable (fun x => tone k h u (X x)) μ := by
  have q : Continuous (tone k h u) := by unfold tone; fun_prop
  exact Integrable.of_bound (q.measurable.comp hx).aestronglyMeasurable (2^k)
    (Eventually.of_forall fun x => tone_bound k h u (X x))

theorem wave_avg (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hx : Measurable X) (k : ℕ) (p : 0 < h) :
    Integrable (fun x => wave k h (X x)) μ ∧
    (∫ x, wave k h (X x) ∂μ) =
      (2/h^2)^(k+1) * ∫ u in Ioc 0 h, ∫ x, tone k h u (X x) ∂μ := by
  let ν := volume.restrict (Ioc 0 h)
  let f : Ω → ℝ → ℝ := fun x u => tone k h u (X x)
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    have a : Measurable (Function.uncurry f) := by
      change Measurable (fun z : Ω × ℝ => tone k h z.2 (X z.1))
      unfold tone
      fun_prop
    exact Integrable.of_bound a.aestronglyMeasurable (2^k)
      (Eventually.of_forall fun z => tone_bound k h z.2 (X z.1))
  simp_rw [average k p]
  refine ⟨hf.integral_prod_left.const_mul _,?_⟩
  rw [integral_const_mul]
  exact congrArg (fun x => (2/h^2)^(k+1)*x) (integral_integral_swap hf)

theorem kill (hx : Measurable X)
    (zero : ∀ u : ℝ, |u| ≤ d → (∫ x, sin (u*X x) ∂μ) = 0)
    (p : 0 < h) (k : ℕ) {u : ℝ} (hu : |u|+k*h ≤ d) :
    (∫ x, tone k h u (X x) ∂μ) = 0 := by
  induction k generalizing u with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hu
    simpa [tone] using zero u hu
  | succ k ih =>
    push_cast at hu
    have h1 : |u+h| + k*h ≤ d := by linarith [abs_add_le u h,abs_of_pos p]
    have h2 : |u-h| + k*h ≤ d := by linarith [abs_sub u h,abs_of_pos p]
    have e : ∀ y, tone (k+1) h u y =
        tone k h u y - (tone k h (u+h) y+tone k h (u-h) y)/2 := by
      intro y
      unfold tone
      rw [add_mul,sub_mul,sin_add,sin_sub,pow_succ]
      ring
    simp_rw [e]
    have v := tone_ok μ hx k h (u+h)
    have w := tone_ok μ hx k h (u-h)
    have vw : Integrable (fun x => tone k h (u+h) (X x) + tone k h (u-h) (X x)) μ := v.add w
    rw [integral_sub (tone_ok μ hx k h u) (vw.div_const 2),integral_div,
      integral_add v w,ih h1,ih h2,ih (by linarith)]
    norm_num

theorem wave_zero (hx : Measurable X)
    (zero : ∀ u : ℝ, |u| ≤ d → (∫ x, sin (u*X x) ∂μ) = 0)
    (p : 0 < h) (k : ℕ) (hk : (k+1:ℝ)*h ≤ d) :
    (∫ x, wave k h (X x) ∂μ) = 0 := by
  rw [(wave_avg μ hx k p).2]
  have q : ∀ u ∈ Ioc 0 h, (∫ x, tone k h u (X x) ∂μ) = 0 := by
    intro u hu
    apply kill hx zero p
    rw [abs_of_pos hu.1]
    linarith [hu.2]
  rw [setIntegral_eq_zero_of_forall_eq_zero q, mul_zero]

end
end ModularTime.Orientation

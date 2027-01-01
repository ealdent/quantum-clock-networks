import WeightOrder

/-! # Quantitative separation for approximate spatial tests

Under normalization and the smooth pointwise order, the inverse-density
second moment must grow as the spatial test values approach zero.
-/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ OrderTest
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

variable {G : L → Prop} {ℓ : ↥(domain G) →ₗ[ℂ] ℂ}

private theorem moment_test (hv : G metric.v) (hw : G metric.w) {t : ℝ} (ht : 0 ≤ t) :
    Pointwise (square (label hw) + ((t^2:ℝ):ℂ) • square (label hv) +
      ((-2*t:ℝ):ℂ) • unit G) := by
  intro z
  let v := region.calculus.value z metric.v
  let w := region.calculus.value z metric.w
  have he : 1 ≤ v * w := volume_inverse_bound z
  refine ⟨w^2 + t^2 * v^2 + -2*t, ?_, ?_⟩
  · nlinarith [sq_nonneg (w-t*v),mul_nonneg ht (sub_nonneg.mpr he)]
  · simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,square,adj_label,times_val,label_val,unit_val,mul_one,Complex.ofReal_add,
      Complex.ofReal_mul,v,w,pow_two]

private theorem moment_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ b + t^2 * a + -2*t) : 1 ≤ a*b := by
  have pa : 0 < a := by
    refine ha.lt_of_ne fun h0 => ?_
    have e := h (b+1) (by linarith)
    rw [← h0,mul_zero] at e
    linarith
  have e := h (1/a) (by positivity)
  field_simp at e
  nlinarith

theorem OrderPositive.moments (ho : OrderPositive ℓ) (hn : ℓ (unit G) = 1)
    (hv : G metric.v) (hw : G metric.w) :
    1 ≤ (ℓ (square (label hv))).re * (ℓ (square (label hw))).re := by
  obtain ⟨a,ha,ea⟩ := ho.squares (label hv)
  obtain ⟨b,hb,eb⟩ := ho.squares (label hw)
  rw [ea,eb,Complex.ofReal_re,Complex.ofReal_re]
  apply moment_bound ha hb
  intro t ht
  obtain ⟨x,hx,ex⟩ := ho _ (moment_test hv hw ht)
  rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hn,ea,eb,mul_one,
    ← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_add,Complex.ofReal_inj] at ex
  rwa [ex]

/-- The two imaginary parts together measure the volume second moment.
A bounded inverse-density second moment prevents both tests tending to zero. -/
theorem OrderPositive.probe_bound (ho : OrderPositive ℓ) (hn : ℓ (unit G) = 1)
    (hv : ∀ f : R, G (smearedVolume f)) (hw : G metric.w) :
    1 ≤ ((ℓ ⟨_,spatialProbe_mem hv (cs 0) (sn 0)⟩).im +
      (ℓ ⟨_,spatialProbe_mem hv (-sn 0) (cs 0)⟩).im) *
        (ℓ (square (label hw))).re := by
  have f := congrArg ℓ (spatialProbe_sum (volume_label hv)
    (spatialProbe_mem hv _ _) (spatialProbe_mem hv _ _))
  rw [map_add,map_smul,smul_eq_mul] at f
  rw [← Complex.add_im,f,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add]
  exact ho.moments hn (volume_label hv) hw

#print axioms OrderPositive.moments
#print axioms OrderPositive.probe_bound
end ADM.Quantum.Weight

import HorizontalGaugeRatios
import HorizontalGaugeObservations

/-! # Weak kinetic identities pass to bounded invariant quotients -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {w p f g : Ω → ℝ} {R : Tests Ω} {M N : ℝ}

structure Equation (μ : Measure Ω) (w p f g : Ω → ℝ) : Prop where
  meas : AEStronglyMeasurable f μ
  rate : AEStronglyMeasurable g μ
  eq : ∫ z, f z * w z ∂μ = ∫ z, g z * p z ∂μ

theorem weighted_limit {a : ℕ → Ω → ℝ}
    (hw : Integrable w μ) (hm : ∀ n, AEStronglyMeasurable (a n) μ)
    (hb : ∀ n z, |a n z| ≤ M)
    (hl : ∀ᵐ z ∂μ, Tendsto (fun n => a n z) atTop (𝓝 (f z))) :
    Tendsto (fun n => ∫ z, a n z*w z ∂μ) atTop (𝓝 (∫ z, f z*w z ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => M*‖w z‖)
    (fun n => (hm n).mul hw.aestronglyMeasurable) (hw.norm.const_mul M)
    (fun n => Eventually.of_forall fun z => ?_) (hl.mono fun z h => h.mul_const _)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb n z) (norm_nonneg _)

theorem Equation.limit {a b : ℕ → Ω → ℝ} (hw : Integrable w μ) (hp : Integrable p μ)
    (he : ∀ n, Equation μ w p (a n) (b n))
    (ha : ∀ n z, |a n z| ≤ M) (hb : ∀ n z, |b n z| ≤ N)
    (hfa : ∀ᵐ z ∂μ, Tendsto (fun n => a n z) atTop (𝓝 (f z)))
    (hgb : ∀ᵐ z ∂μ, Tendsto (fun n => b n z) atTop (𝓝 (g z))) :
    Equation μ w p f g := by
  have hma := fun n => (he n).meas
  have hmb := fun n => (he n).rate
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hma hfa,
    aestronglyMeasurable_of_tendsto_ae atTop hmb hgb,
    tendsto_nhds_unique (weighted_limit hw hma ha hfa) ?_⟩
  exact (weighted_limit hp hmb hb hgb).congr (fun n => (he n).eq.symm)

theorem Flat.equation (h : Flat R f) (hb : ∀ z, |f z| ≤ M)
    (hw : Integrable w μ) (hp : Integrable p μ)
    (hid : ∀ {a b}, R.ok a b → Equation μ w p a b) :
    Equation μ w p f 0 := by
  obtain ⟨a,r,ha,⟨K,hk,hr⟩,hs⟩ := h.steps
  apply Equation.limit (M:=M) (N:=K*M) hw hp (fun n => hid (hs n))
  · intro n z
    have h := approximation n (ha z).1.le (ha z).2
    rw [abs_mul,abs_of_nonneg (h.1.trans h.2.1)]
    exact (mul_le_of_le_one_right (abs_nonneg _) h.2.2).trans (hb z)
  · intro n z
    have h := approximation n (ha z).1.le (ha z).2
    rw [abs_mul,abs_of_nonneg h.1]
    apply (mul_le_of_le_one_right (abs_nonneg _) (h.2.1.trans h.2.2)).trans
    rw [abs_mul]
    exact mul_le_mul (hr z) (hb z) (abs_nonneg _) hk
  · exact Eventually.of_forall fun z => by
      simpa only [mul_one] using
        (approximation_limit (ha z).1 (ha z).2).1.const_mul (f z)
  · exact Eventually.of_forall fun z => by
      simpa only [mul_zero,Pi.zero_apply] using
        (approximation_limit (ha z).1 (ha z).2).2.const_mul (r z*f z)

#print axioms Equation.limit
#print axioms Flat.equation
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal

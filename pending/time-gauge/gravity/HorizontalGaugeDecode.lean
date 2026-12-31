import HorizontalGaugeScale

/-! # Exact recovery of a directional metric component from its own tail -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular
namespace Tail

variable {ρ : Measure V} [IsProbabilityMeasure ρ]
    {r : ℕ} {J : Jacobian} {p : Profile r} {F G : V → ℝ} {A : Tape}

/-- Negligible normalized differences. All H^(r+1/2) errors satisfy
this test by the dyadic Parseval estimate in the note. -/
def SmoothError (r : ℕ) (G : V → ℝ) : Prop :=
  ∀ᵐ x ∂(volume : Measure V), ∀ᵐ v ∂(volume : Measure V),
    Tendsto (fun n => tape r G n x v) atTop (𝓝 0)

/-- The hypotheses are on one positive scalar reading. The first
pass uses the measured angular covariance. The log chain rule and
the negligible Jacobian error give the independent second pass. -/
structure Typical (p : Profile r) (F : V → ℝ) (J : Jacobian) : Prop where
  pos : ∀ x, 0 < F x
  cont : Continuous F
  invertible : ∀ x, (J x).det ≠ 0
  volume_cont : Continuous fun x => |(J x).det|
  primary : Samples p J F (tape r F)
  smooth : SmoothError r (logVol J)
  chain : ∀ᵐ x ∂(volume : Measure V), ∀ᵐ v ∂(volume : Measure V),
    Tendsto (fun n => tape r (Real.log ∘ F) n x v - (F x)⁻¹ * tape r F n x v)
      atTop (𝓝 0)

theorem Samples.transfer (h : Samples p J F (tape r F)) (hc : SmoothError r (G-F)) :
    Samples p J F (tape r G) := by
  filter_upwards [h,hc] with x hx he
  filter_upwards [hx,he] with v hv he'
  have ht := stable hv he'
  simp only [tape_sub,add_sub_cancel] at ht
  exact ht

theorem Typical.second (h : Typical p F J) :
    Samples p J 1 (tape r ((Real.log ∘ F) + (degree r/6) • logVol J)) := by
  filter_upwards [h.primary,h.smooth,h.chain] with x hp hs hc
  filter_upwards [hp,hs,hc] with v hv he hd
  have hx := h.pos x
  have ht : Tendsto (stat (fun n => (F x)⁻¹ * tape r F n x v))
      atTop (𝓝 (p.C (J x v))) := by
    have hh := hv.const_mul ((F x)⁻¹ ^ 2)
    rw [show (F x)⁻¹ ^ 2 * (F x ^ 2 * p.C (J x v)) = p.C (J x v) by field_simp] at hh
    apply hh.congr
    intro i
    simp only [stat,avg,mul_pow,← Finset.mul_sum]
    ring
  have he' := he.const_mul (degree r/6)
  rw [mul_zero] at he'
  have hw := stable (stable ht hd) he'
  simpa only [tape_add,tape_mul,add_sub_cancel,Pi.one_apply,one_pow,one_mul] using hw

/-- A tape with the right primary statistics suffices, even if its
low-frequency values are corrupted or missing. -/
theorem Typical.exact_read (h : Typical p F J) (hr : ρ ≪ volume)
    (hm : ∀ n, Measurable (Function.uncurry (A n))) (ha : Samples p J F A) (x : V) :
    read ρ p.c r A x = F x := by
  let D : V → ℝ := (Real.log ∘ F) + (degree r/6) • logVol J
  have hd : score ρ p.c r A = D :=
    funext fun y => ha.score_eq hr hm h.pos h.cont h.invertible h.volume_cont y
  have hD : Continuous D := (h.cont.log (fun y => (h.pos y).ne')).add
    ((h.volume_cont.log (fun y => (abs_pos.mpr (h.invertible y)).ne')).const_smul (degree r / 6))
  have hl := h.second.score_eq hr (continuous_joint hD r)
    (fun _ => one_pos) continuous_const h.invertible h.volume_cont x
  unfold read
  rw [hd]
  change score ρ p.c r (tape r D) x = Real.log 1 + degree r/6 * logVol J x at hl
  rw [hl,Real.log_one,zero_add]
  change Real.exp ((Real.log (F x) + degree r/6 * logVol J x) - degree r/6 * logVol J x) = _
  rw [add_sub_cancel_right, Real.exp_log (h.pos x)]

theorem Typical.restored (h : Typical p F J) (hr : ρ ≪ volume) :
    read ρ p.c r (tape r F) = F :=
  funext (h.exact_read hr (continuous_joint h.cont r) h.primary)

/-- This works on the same good set for every allowed perturbation.
The change need not be deterministic or independent of F. -/
theorem Typical.rigid {K : Jacobian} (h : Typical p F J) (hr : ρ ≪ volume)
    (hg : Typical p G K) (hc : SmoothError r (G-F)) : G = F := by
  exact (hg.restored hr).symm.trans (funext
    (h.exact_read hr (continuous_joint hg.cont r) (h.primary.transfer hc)))

#print axioms Samples.transfer
#print axioms Typical.second
#print axioms Typical.restored
#print axioms Typical.rigid
end Tail
end ADM.MovingGauge.Horizontal

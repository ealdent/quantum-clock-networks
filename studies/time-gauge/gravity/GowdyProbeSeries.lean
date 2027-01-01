import GowdyProbeShots

/-! # Finite readouts and summable noise with a fixed shot schedule -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048
open ProbabilityTheory Calibration
open scoped ENNReal


def readings (R : ℕ → ℕ) (x : Data) (i : ℕ) := contrast i (R i) x

def endpoints (R : ℕ → ℕ) (n : ℕ) (x : Data) := estimate (readings R x) n

theorem shifted_readings (R : ℕ → ℕ) (d : ℕ → ℕ → ℝ) (x : Data) :
    readings R (shifted d x) = readings R x := funext fun i => cancel i (R i) x d

theorem offset_free (R : ℕ → ℕ) (n : ℕ) (d : ℕ → ℕ → ℝ) (x : Data) :
    endpoints R n (shifted d x) = endpoints R n x := by
  rw [endpoints,shifted_readings]
  rfl

theorem finite (R : ℕ → ℕ) {n : ℕ} (hn : 0 < n) (x y : Data)
    (h : ∀ i < 3*n, ∀ j < R i, ∀ b, x (i,j,b) = y (i,j,b)) :
    endpoints R n x = endpoints R n y :=
  finite_data _ _ n hn fun i hi => finite_contrast _ _ x y (h i hi)

@[fun_prop] theorem measurable_reading (R : ℕ → ℕ) (i : ℕ) :
    Measurable fun x => readings R x i := measurable_contrast i (R i)

@[fun_prop] theorem measurable_endpoints (R : ℕ → ℕ) (n : ℕ) :
    Measurable (endpoints R n) := by
  have h (m : ℕ) : Measurable fun x => partialSum (readings R x) m := by
    unfold partialSum
    fun_prop
  have hd : Measurable fun x => Calibration.leading (readings R x) n := by
    unfold Calibration.leading
    fun_prop
  have hq : Measurable fun x => subleading (readings R x) n := by
    unfold subleading triple
    fun_prop
  have he' : Measurable fun x =>
      Real.sqrt ((Calibration.leading (readings R x) n)^2 +
        4 * Calibration.leading (readings R x) n / subleading (readings R x) n) :=
    ((hd.pow_const 2).add (((measurable_const (a := (4:ℝ))).mul hd).div hq)).sqrt
  exact ((he'.sub hd).div_const 2).prodMk ((he'.add hd).div_const 2)

/-- Feasible schedules can be chosen independently of all three times. -/
structure Schedule (R : ℕ → ℕ) : Prop where
  positive : ∀ i, 0 < R i
  finite_noise : Summable fun i => 1/Real.sqrt (R i)

def cubic (i : ℕ) := (i+1)^3

theorem cubic_schedule : Schedule cubic where
  positive i := by unfold cubic; positivity
  finite_noise := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr
      (by norm_num : (1:ℝ) < 3/2))
    refine h.congr fun i => ?_
    simp only [cubic,Nat.cast_pow,Real.sqrt_eq_rpow]
    rw [←Real.rpow_natCast_mul (by positivity)]
    norm_num

def scale (s a t : ℝ) := Real.sqrt (3 * pairPower s a t / 2)

def deviation (s a t : ℝ) (R : ℕ → ℕ) (i : ℕ) (x : Data) :=
  |readings R x i - target s a t i|

theorem deviation_nonneg (s a t : ℝ) (R : ℕ → ℕ) (i : ℕ) (x : Data) :
    0 ≤ deviation s a t R i x := abs_nonneg _

namespace Trials

variable {s a t : ℝ} {hs : 0 < s} {ha : 0 < a} {ht : 0 < t}
  {μ : Measure Data} [IsProbabilityMeasure μ] (e : Trials hs ha ht μ)
include e

theorem deviation_lp (R : ℕ → ℕ) (i : ℕ) : MemLp (deviation s a t R i) 2 μ := by
  have h := ((e.contrast_lp i (R i)).sub (memLp_const (target s a t i))).norm
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using h

theorem mean_error (R : ℕ → ℕ) (i : ℕ) (hr : 0 < R i) :
    (∫ x, deviation s a t R i x ∂μ) ≤ scale s a t * (1/Real.sqrt (R i)) := by
  have h := variance_nonneg (deviation s a t R i) μ
  rw [variance_eq_sub (e.deviation_lp R i)] at h
  have he : ∫ x, (deviation s a t R i ^ 2) x ∂μ = Var[contrast i (R i); μ] := by
    rw [variance_eq_integral (measurable_contrast _ _).aemeasurable,e.contrast_mean i hr]
    simp only [Pi.pow_apply,deviation,readings,sq_abs]
  have hc : coupling s a t i ≤ pairPower s a t :=
    (integrated_pair_summable hs ha ht).le_tsum i (fun _ _ => sq_nonneg _)
  rw [he,e.contrast_variance i hr] at h
  have hp : 0 ≤ pairPower s a t := (sq_nonneg _).trans hc
  rw [scale,←div_eq_mul_one_div,←Real.sqrt_div (by positivity)]
  exact Real.le_sqrt_of_sq_le ((sub_nonneg.mp h).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity)))

theorem errors {R : ℕ → ℕ} (hR : Schedule R) :
    Summable fun i => ∫ x, deviation s a t R i x ∂μ :=
  Summable.of_nonneg_of_le (fun i => integral_nonneg (deviation_nonneg _ _ _ _ i))
    (fun i => e.mean_error R i (hR.positive i)) (hR.finite_noise.mul_left (scale s a t))

theorem summable_ae {R : ℕ → ℕ} (hR : Schedule R) :
    ∀ᵐ x ∂μ, Summable fun i => readings R x i - target s a t i := by
  let E := fun i x => ENNReal.ofReal (deviation s a t R i x)
  have m (i : ℕ) : AEMeasurable (E i) μ :=
    (e.deviation_lp R i).aemeasurable.ennreal_ofReal
  have p (i : ℕ) : 0 ≤ᵐ[μ] deviation s a t R i :=
    Eventually.of_forall (deviation_nonneg _ _ _ _ i)
  have heq (i : ℕ) : (∫⁻ x, E i x ∂μ) = ENNReal.ofReal (∫ x, deviation s a t R i x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal ((e.deviation_lp R i).integrable (by norm_num)) (p i)).symm
  have h : (∫⁻ x, ∑' i, E i x ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum m]
    simp_rw [heq]
    rw [←ENNReal.ofReal_tsum_of_nonneg
      (fun i => integral_nonneg (deviation_nonneg s a t R i)) (e.errors hR)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum m) h] with x hx
  refine Summable.of_abs ((ENNReal.summable_toReal hx.ne).congr fun i => ?_)
  exact ENNReal.toReal_ofReal (deviation_nonneg s a t R i x)

theorem consistent {R : ℕ → ℕ} (hR : Schedule R) (hne : t ≠ a) :
    ∀ᵐ x ∂μ, ∀ d : ℕ → ℕ → ℝ,
      Tendsto (fun n => endpoints R n (shifted d x)) atTop (𝓝 (a,t)) := by
  filter_upwards [e.summable_ae hR] with x hx
  intro d
  simp only [offset_free]
  exact ((fits hs ha ht).noise hx).estimate_limit ha ht hne

end Trials

#print axioms finite
#print axioms offset_free
#print axioms measurable_endpoints
#print axioms cubic_schedule
#print axioms Trials.mean_error
#print axioms Trials.summable_ae
#print axioms Trials.consistent
end ADM.Gowdy.Operator.Probe

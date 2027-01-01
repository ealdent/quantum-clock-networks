import HorizontalGaugeTape

/-! # Factorization of the angular reading into amplitude and volume -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular
namespace Tail

abbrev Jacobian := V → V →L[ℝ] V
def logVol (J : Jacobian) (x : V) := Real.log |(J x).det|

structure Profile (r : ℕ) where
  C : V → ℝ
  c : ℝ
  pos : 0 < c
  size : volume.real {v | C v < 1} = c
  hom : ∀ v t, C (Real.exp t • v) = Real.exp (degree r * t) * C v

variable {ρ : Measure V} [IsProbabilityMeasure ρ]
    {r : ℕ} {J : Jacobian} {p : Profile r} {F : V → ℝ} {A : Tape}

def Samples (p : Profile r) (J : Jacobian) (F : V → ℝ) (A : Tape) : Prop :=
  ∀ᵐ x ∂(volume : Measure V), ∀ᵐ v ∂(volume : Measure V),
    Tendsto (stat (fun n => A n x v)) atTop (𝓝 (F x^2 * p.C (J x v)))

def jac (r : ℕ) (J : Jacobian) (F : V → ℝ) (x : V) : V →L[ℝ] V :=
  Real.exp (2 * Real.log (F x) / degree r) • J x

theorem jac_det (J : Jacobian) (F : V → ℝ) (r : ℕ) (x : V) :
    |(jac r J F x).det| = Real.exp (2 * Real.log (F x) / degree r)^3 * |(J x).det| := by
  change |LinearMap.det (Real.exp _ • (J x).toLinearMap)| = _ * |LinearMap.det (J x).toLinearMap|
  rw [LinearMap.det_smul,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _)]
  simp [V,Axis]

theorem Samples.ordered (h : Samples p J F A) (hf : ∀ x, 0 < F x) :
    ∀ᵐ x ∂(volume : Measure V), ∀ᵐ v ∂(volume : Measure V),
      Tendsto (stat (fun n => A n x v)) atTop (𝓝 (p.C (jac r J F x v))) := by
  filter_upwards [h] with x hx
  filter_upwards [hx] with v hv
  have hd := degree_pos r
  rw [jac,ContinuousLinearMap.smul_apply,p.hom,
    show degree r * (2 * Real.log (F x) / degree r) = 2 * Real.log (F x) by field_simp,
    two_mul,Real.exp_add,Real.exp_log (hf x),← pow_two]
  exact hv

theorem Samples.score_eq (h : Samples p J F A) (hr : ρ ≪ volume)
    (hm : ∀ n, Measurable (Function.uncurry (A n)))
    (hf : ∀ x, 0 < F x) (fc : Continuous F)
    (hj : ∀ x, (J x).det ≠ 0) (hc : Continuous (fun x => |(J x).det|)) (x : V) :
    score ρ p.c r A x = Real.log (F x) + degree r / 6 * logVol J x := by
  let K : Jacobian := jac r J F
  have hp (y : V) : 0 < |(K y).det| := by
    rw [show K = jac r J F from rfl, jac_det]
    exact mul_pos (by positivity) (abs_pos.mpr (hj y))
  have ha : Continuous (fun y => |(K y).det|) := by
    unfold K
    simp_rw [jac_det]
    have ht := fc.log (fun y => (hf y).ne')
    exact ((Real.continuous_exp.comp (((continuous_const.mul ht).div_const _))).pow 3).mul hc
  have h1 : Continuous (fun y => |(K y).det|/(1+|(K y).det|)) :=
    ha.div (continuous_const.add ha) (by intro y; positivity)
  let T : Tape := fun n y v => A n (x+y) v
  have hT (n : ℕ) : Measurable (Function.uncurry (T n)) :=
    (hm n).comp (show Measurable (fun z : V × V => (x + z.1,z.2)) by fun_prop)
  have ht := (measurePreserving_add_left (volume : Measure V) x).quasiMeasurePreserving.ae
    (h.ordered hf)
  have he := decode_eq (C:=p.C) (Y:=T) hT p.pos p.size hr
    (fun y => K (x+y)) (fun y => abs_pos.mp (hp _))
    ((h1.comp (continuous_const.add continuous_id)).continuousAt) ht
  unfold score
  change degree r / 6 * Real.log
    (decode volume ρ p.c T / (1-decode volume ρ p.c T)) = _
  simp only [he,add_zero]
  have h0 := hp x
  rw [show |(K x).det| / (1 + |(K x).det|) / (1 - |(K x).det| / (1 + |(K x).det|)) =
      |(K x).det| by field_simp; ring]
  unfold K logVol
  rw [jac_det, Real.log_mul (by positivity) (abs_pos.mpr (hj _)).ne',Real.log_pow,Real.log_exp]
  have hd := degree_pos r
  push_cast
  field_simp
  ring

#print axioms jac_det
#print axioms Samples.ordered
#print axioms Samples.score_eq
end Tail
end ADM.MovingGauge.Horizontal

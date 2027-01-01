import ModularTime.AreaEarlyMass

/-! Monotone response at all positive frequency-area products.
The second integral differentiation is dominated by the outer
probability density, independently of log area. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1250000

def cross (x : ℝ) := (2/π)*∫ y in Ioi (0:ℝ), bessel (2*x*y)*weight y
def response (u : ℝ) := cross (exp u)

theorem response_deriv (u : ℝ) : HasDerivAt response (-rawSlope (exp u)) u := by
  let F := fun x y : ℝ => bessel (2*exp x*y)*weight y
  let μ := volume.restrict (Ioi (0:ℝ))
  have hi (x : ℝ) : Integrable (F x) μ :=
    scaled_int (show 0 < 2*exp x by positivity)
  have hd (y : ℝ) (hy : 0 < y) (x : ℝ) :
      HasDerivAt (fun t => F t y) (-part (exp x) y) x := by
    have hz : 0 < 2*exp x*y := by positivity
    have he := ((hasDerivAt_exp x).const_mul 2).mul_const y
    have h := ((bessel_deriv hz).comp x he).mul_const (weight y)
    convert h using 1
    rw [neg_div',div_mul_cancel₀ _ hz.ne',neg_mul,part]
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (x₀:=u)
    (F':=fun x y => -part (exp x) y) zero_lt_one
    (Eventually.of_forall (fun x => (hi x).aestronglyMeasurable)) (hi u)
    (part_cont _).neg.aestronglyMeasurable
    (Eventually.of_forall fun y x _ => by rw [norm_neg];exact part_bound _ _)
    weight_int ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono
      (fun y hy x _ => hd y hy x))).2
  rw [integral_neg] at h
  unfold rawSlope
  rw [← mul_neg]
  exact h.const_mul _

theorem response_secant {u v : ℝ} (h : u < v) :
    rawSlope (exp v)*(v-u) ≤ response u-response v ∧
    response u-response v ≤ rawSlope (exp u)*(v-u) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope response
    (fun x => -rawSlope (exp x)) h
    (fun t _ => (response_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => response_deriv t)
  have h1 := slope_anti (mem_Ici.mpr (exp_pos u).le) (mem_Ici.mpr (exp_pos c).le)
    (exp_le_exp.mpr hc.1.le)
  have h2 := slope_anti (mem_Ici.mpr (exp_pos c).le) (mem_Ici.mpr (exp_pos v).le)
    (exp_le_exp.mpr hc.2.le)
  have hp := sub_pos.mpr h
  rw [eq_div_iff hp.ne'] at he
  constructor <;> linarith only [he,mul_le_mul_of_nonneg_right h1 hp.le,
    mul_le_mul_of_nonneg_right h2 hp.le]

theorem response_anti : StrictAnti response := by
  intro x y h
  exact sub_pos.mp ((mul_pos (slope_pos _) (sub_pos.mpr h)).trans_le (response_secant h).1)

end ModularTime.Gowdy.Early

import ModularTime.AreaFollowPrices

/-! Full-band Fisher information for measuring the raw momentum
dilation of the instantaneous ground with unknown reciprocal gains. -/
noncomputable section
namespace ModularTime.Gowdy.VacuumReadout
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1500000

def signal (x : ℝ) := 1 / √(1+(2*x)^2)
def slope (x : ℝ) := (2*x)^2 / ((1+(2*x)^2)*√(1+(2*x)^2))
def info (x : ℝ) := (2*x)^4 / ((1+(2*x)^2)^2*(2+(2*x)^2))
def rate := π*(4*√2-5)/8

theorem signal_deriv (x : ℝ) :
    HasDerivAt signal (-(4*x)/((1+(2*x)^2)*√(1+(2*x)^2))) x := by
  have hp : 0 < 1+(2*x)^2 := by positivity
  have hh := (hasDerivAt_const x (1:ℝ)).div
    ((Follow.denominator_deriv x).sqrt hp.ne') (by positivity)
  convert hh using 1
  rw [Real.sq_sqrt hp.le]
  field_simp
  ring

theorem slope_at (x u : ℝ) :
    HasDerivAt (fun t => signal (x*exp t)) (-slope (x*exp u)) u := by
  convert (signal_deriv (x*exp u)).comp u ((Real.hasDerivAt_exp u).const_mul x) using 1
  unfold slope
  field_simp
  ring

theorem info_eq (x : ℝ) : slope x^2/(1+signal x^2) = info x := by
  unfold slope signal info
  rw [div_pow,div_pow,mul_pow (1+(2*x)^2) (√(1+(2*x)^2)),Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem info_partial (x : ℝ) :
    info x = -3/(1+(2*x)^2)+4*Follow.speed x+2/(1+(√2*x)^2) := by
  unfold info Follow.speed Follow.tilt
  rw [mul_pow (√2) x,Real.sq_sqrt (by norm_num)]
  field_simp
  ring

def primitive (x : ℝ) :=
  -3/2*arctan (2*x)+4*Follow.arc x+√2*arctan (√2*x)

theorem primitive_deriv (x : ℝ) : HasDerivAt primitive (info x) x := by
  have hh := ((((hasDerivAt_id' x).const_mul (2:ℝ)).arctan.const_mul (-3/2)).add
    ((Follow.arc_deriv x).const_mul 4)).add
    (((hasDerivAt_id' x).const_mul (√2)).arctan.const_mul (√2))
  convert hh using 1
  rw [info_partial]
  have hs : √2^2=(2:ℝ) := Real.sq_sqrt (by norm_num)
  rw [show √2*(1/(1+(√2*x)^2)*(√2*1))=√2*(√2/(1+(√2*x)^2)) by ring,
    show √2*(√2/(1+(√2*x)^2))=2/(1+(√2*x)^2)
    by rw [← mul_div_assoc,← sq,hs]]
  ring

theorem primitive_limit : Tendsto primitive atTop (𝓝 rate) := by
  have h (a : ℝ) (ha : 0 < a) :
      Tendsto (fun x => arctan (a*x)) atTop (𝓝 (π/2)) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.const_mul_atTop ha)
  convert ((((h 2 (by norm_num)).const_mul (-3/2)).add
    (Follow.arc_limit.const_mul 4)).add ((h (√2) (by positivity)).const_mul (√2))) using 2
  unfold rate
  ring

theorem integral :
    IntegrableOn info (Ioi 0) ∧ (∫ x in Ioi 0, info x) = rate := by
  have hc := (primitive_deriv 0).continuousAt.continuousWithinAt (s:=Ici 0)
  have hi := integrableOn_Ioi_deriv_of_nonneg hc (fun x _ => primitive_deriv x)
    (fun x _ => by unfold info; positivity) primitive_limit
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc (fun x _ => primitive_deriv x) hi primitive_limit]
  simp [primitive,Follow.arc]

theorem metric_comparison : 0 < rate ∧ rate < 4*(π/32) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h1 : 0 < 4*√2-5 := by nlinarith [Real.sqrt_nonneg 2]
  have h2 : 4*√2-5 < 1 := by nlinarith
  unfold rate
  exact ⟨by positivity,by linarith only [mul_lt_mul_of_pos_left h2 Real.pi_pos]⟩

end ModularTime.Gowdy.VacuumReadout

import ModularTime.AreaClockChainRule
import ModularTime.AreaFreeWeights

/-! Integrated cost of producing a specified probability. The parameter
c in [0,1] is the ratio of the speed weights of the two branches. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory Filter Topology
open scoped Interval
set_option maxHeartbeats 1650000
variable {c C m a b : ℝ}

def toll (c m : ℝ) := √(1+c*m/(1-m))/2
def action (c m : ℝ) := ∫ x in (0:ℝ)..m, toll c x

theorem toll_cont (c : ℝ) (hx : m < 1) : ContinuousAt (toll c) m := by
  unfold toll
  fun_prop (disch := exact (sub_pos.mpr hx).ne')

theorem toll_cont_on (c : ℝ) (h : b < 1) : ContinuousOn (toll c) (Icc a b) :=
  continuousOn_of_forall_continuousAt (fun _ hx => toll_cont c (hx.2.trans_lt h))

theorem toll_int (c : ℝ) (hl : a ≤ b) (hh : b < 1) :
    IntervalIntegrable (toll c) volume a b := by
  have hi := toll_cont_on (a:=a) c hh
  rw [← uIcc_of_le hl] at hi
  exact hi.intervalIntegrable

theorem action_deriv (c : ℝ) (hm : m ∈ Ico (0:ℝ) 1) :
    HasDerivAt (action c) (toll c m) m :=
  intervalIntegral.integral_hasDerivAt_right (toll_int c hm.1 hm.2)
    (ContinuousAt.stronglyMeasurableAtFilter (s:=Iio (1:ℝ)) isOpen_Iio
      (fun _ hx => toll_cont c hx) m hm.2) (toll_cont c hm.2)

theorem toll_form (hc : 1 ≤ C) (hm : m ∈ Icc (0:ℝ) (1/2)) :
    (2*toll (1/C) m)^2*atten C m = 1 := by
  have hp := zero_lt_one.trans_le hc
  have h1 : 0 < 1-m := by linarith only [hm.2]
  have h2 := zero_lt_one.trans_le (den_ge hc (show m ≤ 1 by linarith only [hm.2]))
  have h3 : 0 ≤ 1+1/C*m/(1-m) := add_nonneg zero_le_one
    (div_nonneg (mul_nonneg (one_div_pos.mpr hp).le hm.1) h1.le)
  rw [toll,mul_div_cancel₀ _ (by norm_num),Real.sq_sqrt h3,atten]
  field_simp
  unfold den
  ring

theorem action_increasing (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : b < 1) (hl : a < b) :
    action c a < action c b := by
  rw [action,action,← intervalIntegral.integral_add_adjacent_intervals
    (toll_int c ha (hl.trans hb)) (toll_int c hl.le hb),lt_add_iff_pos_right]
  apply intervalIntegral.integral_pos hl (toll_cont_on c hb)
  · exact fun _ _ => div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  refine ⟨a,left_mem_Icc.mpr hl.le,?_⟩
  have hp := sub_pos.mpr (hl.trans hb)
  unfold toll
  positivity

theorem action_zero (m : ℝ) : action 0 m = m/2 := by
  simp [action,toll,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem action_one (hm : m ∈ Ico (0:ℝ) 1) : action 1 m = 1-√(1-m) := by
  have h : ∀ x ∈ [[(0:ℝ),m]], HasDerivAt (fun y : ℝ => -√(1-y)) (toll 1 x) x := by
    rw [uIcc_of_le hm.1]
    intro x hx
    have hp := sub_pos.mpr (hx.2.trans_lt hm.2)
    convert (((hasDerivAt_id' x).const_sub 1).sqrt hp.ne').neg using 1
    rw [toll,one_mul,show 1+x/(1-x) = 1/(1-x) by field_simp; ring,
      Real.sqrt_div zero_le_one,Real.sqrt_one]
    ring
  rw [action,intervalIntegral.integral_eq_sub_of_hasDerivAt h (toll_int 1 hm.1 hm.2)]
  simp only [sub_zero,Real.sqrt_one]
  ring

end ModularTime.Gowdy.Window

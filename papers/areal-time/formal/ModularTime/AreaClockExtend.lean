import ModularTime.AreaClockTrace

/-! A localized continuation in the frame undoing the field motion.
The modal decay rate depends on the excitation. The same construction
works for endpoint and interior readings, and includes zero modes. -/
noncomputable section
namespace ModularTime.Gowdy.ClockTrace
open Real Set MeasureTheory Filter
open scoped Interval
set_option maxHeartbeats 1050000

def packet (r t x : ℝ) := Real.exp (-r*|x-t|)
def rate (a b : ℝ) := √(a/b)

variable {a b r t x : ℝ}

theorem at_center (r t : ℝ) : packet r t t = 1 := by simp [packet]

theorem contract (hr : 0 ≤ r) (t x : ℝ) : (packet r t x)^2 ≤ 1 :=
  pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (abs_nonneg _)))

theorem left (r : ℝ) (ht : x < t) :
    HasDerivAt (packet r t) (r*packet r t x) x := by
  have he : packet r t =ᶠ[nhds x] (fun z => exp (r*(z-t))) := by
    filter_upwards [eventually_lt_nhds ht] with z hz
    simp only [packet,abs_of_neg (sub_neg.mpr hz),neg_mul_neg]
  rw [he.eq_of_nhds]
  have hh := (((hasDerivAt_id' x).sub_const t).const_mul r).exp
  apply HasDerivAt.congr_of_eventuallyEq _ he
  simpa only [mul_one,one_mul,mul_comm r] using hh

theorem right (r : ℝ) (ht : t < x) :
    HasDerivAt (packet r t) ((-r)*packet r t x) x := by
  have he : packet r t =ᶠ[nhds x] (fun z => exp (-r*(z-t))) := by
    filter_upwards [eventually_gt_nhds ht] with z hz
    simp [packet,abs_of_pos (sub_pos.mpr hz)]
  rw [he.eq_of_nhds]
  have hh := (((hasDerivAt_id' x).sub_const t).const_mul (-r)).exp
  apply HasDerivAt.congr_of_eventuallyEq _ he
  simpa only [mul_one,one_mul,mul_comm (-r)] using hh

theorem packet_int (hr : 0 ≤ r) (ht : t ∈ Icc (0:ℝ) 1) :
    let B := ∫ x in (0:ℝ)..1, (packet r t x)^2
    B ≤ 1 ∧ r*B ≤ 1 := by
  have hc : Continuous (fun x => (packet r t x)^2) := by unfold packet; fun_prop
  constructor
  · have hh := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
      (hc.intervalIntegrable _ _) (intervalIntegrable_const (c:=1)) (fun x _ => contract hr t x)
    simpa using hh
  · have hd (c : ℝ) (x : ℝ) : HasDerivAt (fun z => exp (c*(z-t))) (c*exp (c*(x-t))) x := by
      simpa only [mul_one,one_mul,mul_comm c] using (((hasDerivAt_id' x).sub_const t).const_mul c).exp
    have hi (c a b : ℝ) :
        (∫ z in a..b, c*exp (c*(z-t))) = exp (c*(b-t))-exp (c*(a-t)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd c z)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hl : (2*r)*(∫ x in (0:ℝ)..t, (packet r t x)^2) ≤ 1 := by
      rw [← intervalIntegral.integral_const_mul]
      have he : EqOn (fun z => (2*r)*(packet r t z)^2)
          (fun z => (2*r)*exp (2*r*(z-t))) [[(0:ℝ),t]] := by
        rw [uIcc_of_le ht.1]
        intro z hz
        dsimp only [packet]
        rw [abs_of_nonpos (sub_nonpos.mpr hz.2),neg_mul_neg,
          show 2*r*(z-t) = r*(z-t)+r*(z-t) by ring,exp_add,sq]
      rw [intervalIntegral.integral_congr he,hi,sub_self,mul_zero,exp_zero]
      exact sub_le_self _ (exp_pos _).le
    have hu : (-2*r)*(∫ x in t..(1:ℝ), (packet r t x)^2) ≥ -1 := by
      rw [← intervalIntegral.integral_const_mul]
      have he : EqOn (fun z => (-2*r)*(packet r t z)^2)
          (fun z => (-2*r)*exp (-2*r*(z-t))) [[t,(1:ℝ)]] := by
        rw [uIcc_of_le ht.2]
        intro z hz
        dsimp only [packet]
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1),
          show -2*r*(z-t) = -r*(z-t)+ -r*(z-t) by ring,exp_add,sq]
      rw [intervalIntegral.integral_congr he,hi,sub_self,mul_zero,exp_zero]
      linarith only [exp_pos (-2*r*(1-t))]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
      (hc.intervalIntegrable t 1)]
    linarith only [hl,hu]

theorem extend (ha : 0 ≤ a) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    let B := ∫ x in (0:ℝ)..1, packet (rate a b) t x ^ 2
    a*B ≤ weight a b ∧ b*(rate a b)^2*B ≤ weight a b := by
  intro B
  have hh := packet_int (r:=rate a b) (sqrt_nonneg _) ht
  have he : b*(rate a b)^2 = a := by
    rw [rate,Real.sq_sqrt (div_nonneg ha hb.le),mul_div_cancel₀ _ hb.ne']
  have he' : √(a*b)*rate a b = a := by
    rw [rate,← Real.sqrt_mul (mul_nonneg ha hb.le),show a*b*(a/b)=a^2 by field_simp,
      Real.sqrt_sq ha]
  rw [he,and_self]
  apply le_min (mul_le_of_le_one_right ha hh.1)
  calc
    _ = √(a*b)*(rate a b*B) := by rw [← mul_assoc,he']
    _ ≤ _ := mul_le_of_le_one_right (sqrt_nonneg _) hh.2

end ModularTime.Gowdy.ClockTrace

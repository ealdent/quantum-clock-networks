import TorusMotionIdentityMean
import TorusMotionIdentitySlope

/-! # Integration against the homogeneous coefficients -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open Real (exp)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {X A B P : Tensor R}
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 520000

open LatticeLift (pair_rate kin_scale_right)

theorem avg_constant_zero (hA : ∀ i j k, chart.d k (A i j) = 0)
    (hB : ∀ i j, avg (B i j) = 0) : avg (pair A B) = 0 := by
  have h (i j : I) : avg (A i j * B i j) = 0 := by
    rw [LatticeShear.gradient_constant (hA i j),smul_mul_assoc,one_mul,map_smul,hB,smul_zero]
  simp only [pair,map_sum,h,Finset.sum_const_zero]

theorem avg_constant_waveP (hd : Ball s u.t d)
    (hA : ∀ i j k, chart.d k (A i j) = 0) :
    avg (pair A (waveP u d)) = meanP u d * avg (pair A delta) := by
  have e := avg_constant_zero hA (waveP_avg_zero hd)
  rwa [pair_sub,map_sub,sub_eq_zero,pair_rate,map_smul,smul_eq_mul] at e

theorem avg_trace_waveP (hd : Ball s u.t d) :
    avg (pair (g (u.core (low d))).q (waveP u d)) = 3 * meanP u d := by
  have m : avg (3:R) = 3 := by
    rw [show (3:R) = (3:ℝ) • (1:R) by rw [Algebra.smul_def,map_ofNat,mul_one],
      map_smul,avg_one,smul_eq_mul,mul_one]
  rw [avg_constant_waveP hd (low_q_const hd),low_trace hd,m,mul_comm]

theorem avg_waveQ_lowP (hd : Ball s u.t d) :
    avg (pair (waveQ d) (u.P (low d))) = 0 := by
  rw [pair_comm]
  exact avg_constant_zero (low_p_const hd) (waveQ_avg d)

private theorem normal_const (hA : ∀ i j k, chart.d k (A i j) = 0)
    (hB : ∀ i j k, chart.d k (B i j) = 0) (i j k : I) :
    chart.d k (TorusMetric.normal A B i j) = 0 := by
  simp only [TorusMetric.normal,Pi.sub_apply,Pi.smul_apply,both,pair,smul_eq_mul,
    map_sub,Derivation.map_smul,map_sum,Derivation.leibniz,hA,hB,mul_zero,
    zero_add,Finset.sum_const_zero,smul_zero,sub_zero]

theorem low_bend_const (hd : Ball s u.t d) (i j k : I) :
    chart.d k (TorusMetric.bend (u.core (low d)) (u.P (low d)) i j) = 0 := by
  simp only [TorusMetric.bend,Pi.smul_apply,smul_eq_mul,Derivation.leibniz,low_w_const hd,
    normal_const (low_q_const hd) (low_p_const hd),mul_zero,zero_add]

theorem avg_mixed (hd : Ball s u.t d) :
    avg (kappa (u.core (low d)) (u.P (low d)) (waveP u d)) =
      meanP u d * avg (kappa (u.core (low d)) (u.P (low d)) delta) := by
  have h := avg_constant_waveP hd (low_bend_const hd)
  rw [pair_comm,pair_comm _ (delta : Tensor R),kappa_bend,kappa_bend,
    two_mul,two_mul,map_add,map_add] at h
  linarith only [h]

theorem low_kappa_const (hd : Ball s u.t d) (k : I) :
    chart.d k (kappa (u.core (low d)) (u.P (low d)) (u.P (low d))) = 0 := by
  simp only [kappa,kin,both,pair,Derivation.leibniz,smul_eq_mul,map_sub,map_sum,low_q_const hd,
    low_p_const hd,low_w_const hd,d_half,mul_zero,zero_add,Finset.sum_const_zero,sub_zero]

theorem low_slope_const (hd : Ball s u.t d) (i j k : I) :
    chart.d k (slopeK (u.core (low d)) (u.P (low d)) i j) = 0 := by
  simp only [slopeK,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,Derivation.leibniz,
    low_w_const hd,normal_const (low_p_const hd) (low_q_const hd),low_b_const hd,
    low_kappa_const hd,d_half,mul_zero,zero_add,sub_zero]

theorem avg_slopeK (hd : Ball s u.t d) :
    avg (pair (slopeK (u.core (low d)) (u.P (low d))) (waveQ d)) = 0 :=
  avg_constant_zero (low_slope_const hd) (waveQ_avg d)

theorem avg_restK (hd : Ball s u.t d) (z : Q) :
    avg (restK z (u.core (low d)) (waveQ d) (u.P (low d))) =
    avg (diffK z (u.core (low d)) (u.P (low d)) (u.P (low d))) := by
  rw [restK,map_sub,avg_slopeK hd,sub_zero]

#print axioms avg_constant_zero
#print axioms avg_constant_waveP
#print axioms avg_trace_waveP
#print axioms avg_waveQ_lowP
#print axioms low_bend_const
#print axioms avg_mixed
#print axioms low_kappa_const
#print axioms low_slope_const
#print axioms avg_slopeK
#print axioms avg_restK
end ADM.Quantum.Motion

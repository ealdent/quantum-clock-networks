import ADMQuantumAlgebra

/-! # A configuration-independent response to two local refoliation brackets

Lowering the shift with the very metric in its definition leaves the
prescribed one-form. In the sum over a sine and its cosine the connection
terms cancel, while derivatives of the one-form retain the full square
of a freely chosen spatial envelope. -/
noncomputable section
namespace ADM.Quantum.Algebraic
open TorusSpace Wheeler
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 175000

def cov (B f : R) := Metric.wedge chart B (B*f)

theorem cov_apply (B f : R) (k : I) : cov B f k = B^2 * chart.d k f := by
  simp only [cov,Metric.wedge,grad,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Derivation.leibniz]
  ring

theorem lower_pair (B : R) (k : I) :
    sn 0 * cov B (sn 0) k + cs 0 * cov B (cs 0) k = 0 := by
  rw [cov_apply,cov_apply,d_sn,d_cs]
  split <;> ring

theorem derivative_pair (B : R) :
    sn 0 * chart.d 0 (cov B (sn 0) 0) + cs 0 * chart.d 0 (cov B (cs 0) 0) =
    -B^2 := by
  simp only [cov_apply,d_sn,d_cs,ite_true,Derivation.leibniz,smul_eq_mul,map_neg]
  calc
    _ = -B^2 * (sn 0 ^ 2 + cs 0 ^ 2) := by ring
    _ = _ := by rw [circle,mul_one]

theorem conn_pair (B : R) (G : Connection R) :
    sn 0 * lowerConn G (cov B (sn 0)) 0 0 +
    cs 0 * lowerConn G (cov B (cs 0)) 0 0 = 0 := by
  simp only [lowerConn,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  calc
    _ = G k 0 0 * (sn 0 * cov B (sn 0) k + cs 0 * cov B (cs 0) k) := by ring
    _ = _ := by rw [lower_pair,mul_zero]

theorem response (m : Metric chart) (B f : R) :
    lie chart (m.metricShift B (B*f)) m.q 0 0 =
    chart.d 0 (cov B f 0) + chart.d 0 (cov B f 0) - 2 * lowerConn m.G (cov B f) 0 0 := by
  have e : applyVec m.q (m.metricShift B (B*f)) = cov B f :=
    funext (sum_hit m.q m.b m.reverse _)
  rw [m.coordinate_lie]
  rw [e]
  rfl

theorem metric_pair (m : Metric chart) (B : R) :
    sn 0 * lie chart (m.metricShift B (B * sn 0)) m.q 0 0 +
    cs 0 * lie chart (m.metricShift B (B * cs 0)) m.q 0 0 = -2 * B^2 := by
  rw [response,response]
  calc
    _ = 2 * (sn 0 * chart.d 0 (cov B (sn 0) 0) + cs 0 * chart.d 0 (cov B (cs 0) 0)) -
        2 * (sn 0 * lowerConn m.G (cov B (sn 0)) 0 0 +
             cs 0 * lowerConn m.G (cov B (cs 0)) 0 0) := by ring
    _ = _ := by rw [derivative_pair,conn_pair]; ring

#print axioms cov_apply
#print axioms lower_pair
#print axioms derivative_pair
#print axioms conn_pair
#print axioms response
#print axioms metric_pair
end ADM.Quantum.Algebraic

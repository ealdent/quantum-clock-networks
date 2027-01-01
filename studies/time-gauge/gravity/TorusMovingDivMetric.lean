import TorusMovingDivBase

/-! # The unprojected mean in the divergence at the second metric -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Wheeler
open scoped Topology
open TorusStaticKin (reduce)
open TorusLapse (Cap)
open TorusAtlas (Atlas Ball)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1150000

variable {s c ε m n : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {A B P X Y : Tensor R} {v : Vec R} {f : R}

namespace Div

/-- This is a constant vector, but its value can be nonzero on charged data. -/
def mean (B Y : Tensor R) : Vec R :=
  fun a => avg (pair (dT chart a Y) B) • (1:R)

theorem connection (hB : Sym B) (q : Metric chart) (a : I) :
    (2:ℝ) • applyVec q.q (top q.G B) a =
      (2:ℝ) • crossGrad B q.q a - pair B (dT chart a q.q) := by
  have factor (b : R) : (2:ℝ) • b = 2 * b := by rw [Algebra.smul_def,map_ofNat]
  have g (i j : I) : 2 * lowerConn q.G (q.q a) i j =
      chart.d i (q.q a j) + chart.d j (q.q a i) - chart.d a (q.q i j) := by
    rw [q.sq a j,q.sq a i,← q.christoffel]
    simp only [lowerConn,q.sq a]
  have e : (∑ i, ∑ j, B i j * chart.d j (q.q a i)) = crossGrad B q.q a := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hB i j]
  change (2:ℝ) • dot (q.q a) (top q.G B) = _
  rw [← contract_conn,factor,factor,pair]
  simp only [Finset.mul_sum,mul_left_comm (2:R) (B _ _) (lowerConn _ _ _ _),g,
    mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [e,two_mul]
  rfl

theorem connection_vec (hB : Sym B) (q : Metric chart) :
    (2:ℝ) • applyVec q.q (top q.G B) = -(vectorSource B q.q + mean B q.q) := by
  funext a
  rw [Pi.smul_apply,Pi.neg_apply,Pi.add_apply,connection hB,vectorSource,mean,
    LatticeExact.center,pair_comm (dT _ _ _)]
  abel

/-- Divergence in the geometry at z. The mean term is controlled by testing
the momentum increment against a first derivative of that geometry. -/
theorem metric_eq (hd : Ball s u.t d) (hz : Ball s u.t z) :
    (g (u.core z)).divP (momentum u d z) =
      (1/2:ℝ) • applyVec (g (u.core z)).b
        (forcing (u.P d) (displacement d z) - mean (momentum u d z) (g (u.core z)).q) := by
  have hB : Sym (momentum u d z) :=
    fun i j => congrArg₂ (· - ·) (u.sym d i j) (u.sym z i j)
  apply solve
  rw [Metric.divP,apply_add,smul_add,connection_vec hB,← balance hd hz]
  abel

#print axioms connection
#print axioms metric_eq

end Div
end ADM.Quantum.Motion.Moving

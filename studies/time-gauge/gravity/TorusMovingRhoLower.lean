import TorusMovingRhoMetric
import TorusMovingRhoSymbol

/-! # First-order part of the curvature difference

Parallelism expresses the derivative of the inverse with one connection
factor. Every term of lower order therefore has two factors vanishing at
the flat metric, in addition to the increment estimate. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Finset
open scoped Topology
open TorusAtlas (Atlas Ball frame)
open TorusAtlas.Local (JointAt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Rho

open LatticeReduced (connectionLinear)
variable {s c : ℝ}

private theorem linear_sec (u : Atlas s c) (k i j : I) :
    Sec s (fun d => connectionLinear (g (u.core d)).q k i j) :=
  (Sec.half_const s).mul (((first u i k j).add (first u j k i)).sub (first u k i j))

private theorem linear_zero (u : Atlas s c) (k i j : I) :
    connectionLinear (g (u.core (center s))).q k i j = 0 := by
  simp only [connectionLinear,EinsteinVertex.first,EinsteinVertex.gradient,dT,first_zero,
    add_zero,sub_zero,mul_zero]

theorem connection (u : Atlas s c) (k i j : I) :
    Sec s (fun d => (g (u.core d)).G k i j) := by
  simp only [connection_eq,EinsteinVertex.raised]
  exact Sec.sum fun l => (inverse u k l).mul (linear_sec u l i j)

theorem connection_zero (u : Atlas s c) (k i j : I) :
    (g (u.core (center s))).G k i j = 0 := by
  simp only [connection_eq,EinsteinVertex.raised,linear_zero,mul_zero,sum_const_zero]

private theorem db_eq (z : Q) (a i j : I) :
    chart.d a ((g z).b i j) =
      -((∑ l, (g z).G i a l * (g z).b l j) + ∑ l, (g z).b i l * (g z).G j a l) :=
  eq_neg_of_add_eq_zero_left (congrFun (congrFun ((g z).db a) i) j)

theorem db (u : Atlas s c) (a i j : I) :
    Sec s (fun d => chart.d a ((g (u.core d)).b i j)) := by
  simp only [db_eq]
  exact ((Sec.sum fun l => (connection u i a l).mul (inverse u l j)).add
    (Sec.sum fun l => (inverse u i l).mul (connection u j a l))).neg

theorem db_zero (u : Atlas s c) (a i j : I) :
    chart.d a ((g (u.core (center s))).b i j) = 0 := by
  simp only [db_eq,connection_zero,mul_zero,zero_mul,sum_const_zero,add_zero,neg_zero]

private theorem cross_quad (u : Atlas s c) (l i j a k r : I) :
    Quad s (fun d => connectionLinear (g (u.core d)).q l i j *
      chart.d a ((g (u.core d)).b k r)) :=
  (linear_sec u l i j).quad (db u a k r) (linear_zero u l i j) (db_zero u a k r)

private theorem first_quad (u : Atlas s c) (i j : I) :
    Quad s (fun d => firstTerms (u.core d) i j) := by
  have ht (k : I) : (∑ l, (g (u.core (center s))).G l k l) = 0 :=
    sum_eq_zero fun l _ => connection_zero u l k l
  unfold firstTerms
  exact (Quad.sum fun k => ((Quad.sum fun l => cross_quad u l i j k k l).add
    ((Sec.sum fun l => connection u l k l).quad (connection u k i j) (ht k)
      (connection_zero u k i j))).sub (Quad.sum fun l =>
        (connection u k i l).quad (connection u l k j)
          (connection_zero u k i l) (connection_zero u l k j))).sub
    (Quad.sum fun k => Quad.sum fun l => cross_quad u l j k i k l)

theorem lower_quad (u : Atlas s c) : Quad s (fun d => lower (u.core d)) := by
  unfold lower pair
  exact (Quad.sum fun i => Quad.sum fun j =>
    (first_quad u i j).mul (inverse u i j)).mul (volume u)

#print axioms connection
#print axioms connection_zero
#print axioms db
#print axioms db_zero
#print axioms lower_quad
end Rho
end ADM.Quantum.Motion.Moving

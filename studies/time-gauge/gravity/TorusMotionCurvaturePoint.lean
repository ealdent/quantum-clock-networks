import TorusMotionCurvatureBase

/-! # Pointwise curvature estimates

Use one common spatial derivative in each connection. For the strong
curvature bound we differentiate the connection once, expressing the
derivative of the inverse by metric compatibility. -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Finset Filter
open scoped Topology
open TorusAtlas (Atlas Ball)
open TorusLapse (Cap cap_mul cap_sum)
open TorusStaticCurv (ConnCap gradSq grad_bound linear_cap)
open EinsteinVertex (gradient raised)
open LatticeReduced (connectionLinear)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Curvature
variable {x : Point} {z w : Q} {X : Tensor R} {t m n : ℝ}

private theorem connection_eq (he : gradient (g z).q = gradient X) :
    (g z).G = raised (g z).b (connectionLinear X) := by
  change raised (g z).b (EinsteinVertex.first (half R) (gradient (g z).q)) = _
  rw [he]
  rfl

private theorem d_linear (X : Tensor R) (a k i j : I) :
    chart.d a (connectionLinear X k i j) = connectionLinear (dT chart a X) k i j := by
  simp only [connectionLinear, EinsteinVertex.first, gradient, dT,
    Derivation.leibniz, smul_eq_mul, d_half, mul_zero, add_zero, map_add, map_sub]
  rw [chart.commute a i, chart.commute a j, chart.commute a k]

namespace Comparison

theorem connection (h : Comparison z w X t) (hm : ConnCap x (gradient X) m)
    (k i j : I) : Control x t ((g z).G k i j) ((g w).G k i j) (18 * m) := by
  rw [connection_eq h.first, connection_eq h.second,
    show 18 * m = 3 * (2 * (2 * (3/2*m))) by ring]
  exact Control.sum fun l => (h.inv x k l).mul
    (Control.same h.nonneg (linear_cap hm l i j))

private theorem db (h : Comparison z w X t) (x : Point) (k i j : I) :
    Control x t (chart.d k ((g z).b i j)) (chart.d k ((g w).b i j)) 432 := by
  have he (u : Q) : chart.d k ((g u).b i j) =
      -((∑ l, (g u).G i k l * (g u).b l j) + ∑ l, (g u).b i l * (g u).G j k l) :=
    eq_neg_of_add_eq_zero_left (congrFun (congrFun ((g u).db k) i) j)
  have H := h.connection (h.small x)
  rw [he, he, show (432 : ℝ) = 3 * (2 * (18 * 1 * 2)) + 3 * (2 * (2 * (18 * 1))) by norm_num]
  exact ((Control.sum (fun l => (H i k l).mul (h.inv x l j))).add
    (Control.sum (fun l => (h.inv x i l).mul (H j k l)))).neg

theorem d_connection (h : Comparison z w X t) (hm : ConnCap x (gradient X) m)
    (hh : ∀ a, ConnCap x (gradient (dT chart a X)) m) (a k i j : I) :
    Control x t (chart.d a ((g z).G k i j)) (chart.d a ((g w).G k i j)) (3906 * m) := by
  rw [connection_eq h.first, connection_eq h.second,
    show 3906 * m = 3 * (2 * (2 * (3/2*m)) + 2 * (3/2*m * 432)) by ring]
  simp only [raised, map_sum, Derivation.leibniz, smul_eq_mul, d_linear]
  exact Control.sum fun l =>
    ((h.inv x k l).mul (Control.same h.nonneg (linear_cap (hh a) l i j))).add
      ((Control.same h.nonneg (linear_cap hm l i j)).mul (h.db x a k l))

theorem ricci_entry (h : Comparison z w X t) (hm : ConnCap x (gradient X) m)
    (hh : ∀ a, ConnCap x (gradient (dT chart a X)) m) (i j : I) :
    Control x t (ricci chart (g z).G i j) (ricci chart (g w).G i j) (35100 * m) := by
  have H := h.connection hm
  have B := h.connection (h.small x)
  have D := h.d_connection hm hh
  rw [show 35100 * m = 3 * (3906*m + 2 * (3 * (18 * 1) * (18 * m)) +
    3 * (2 * (18 * 1 * (18 * m)))) + 3 * (3906*m) by ring]
  simp only [ricci, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, dT,
    trace, diag, act, slice, jac, map_sum, smul_eq_mul]
  exact (Control.sum fun k =>
    ((D k k i j).add ((Control.sum fun l => B l k l).mul (H k i j))).sub
    (Control.sum fun l => (B k i l).mul (H l k j))).sub
    (Control.sum fun l => D i l j l)

theorem density (h : Comparison z w X t) (hm : ConnCap x (gradient X) m)
    (hh : ∀ a, ConnCap x (gradient (dT chart a X)) m) :
    Control x t (rho z) (rho w) (1263600 * m) := by
  rw [rho_pair, rho_pair, show 1263600 * m = 3 * (3 * (2 * (2 * (35100 * m)))) by ring]
  exact Control.sum fun i => Control.sum fun j => (h.dens x i j).mul (h.ricci_entry hm hh i j)

/-- Retain both gradient factors for the action difference. For the
smeared estimate one gradient factor can instead use the uniform bound. -/
theorem quadratic (h : Comparison z w X t) (hm : ConnCap x (gradient X) m)
    (hn : ConnCap x (gradient X) n) :
    Control x t (EinsteinVertex.contract (g z).dens (g z).G (g z).G)
      (EinsteinVertex.contract (g w).dens (g w).G (g w).G) (419904 * (m * n)) := by
  have H := h.connection hm
  have K := h.connection hn
  rw [EinsteinVertex.contract_eq, EinsteinVertex.contract_eq,
    show 419904 * (m * n) = 3 * (3 * (3 * (3 * (2 * (2 *
      (2 * (18*m * (18*n)) + 2 * (18*m * (18*n)))))))) by ring]
  exact Control.sum fun k => Control.sum fun i => Control.sum fun j => Control.sum fun l =>
    (h.dens x i j).mul (((H k i l).mul (K l k j)).sub ((H l k l).mul (K k i j)))

theorem current (h : Comparison z w X t) (hm : ConnCap x (gradient X) m) (i : I) :
    |eval x ((g z).current (g z).G i)| ≤ 648 * m := by
  have hg : ConnCap x (g z).G (18*m) := fun k j l => (h.connection hm k j l).left
  have hd : Cap x (g z).dens 2 := fun k j => (h.dens x k j).left
  have ht (k : I) : |eval x (trace (g z).G k)| ≤ 3 * (18*m) := by
    simp only [trace, diag, slice, map_sum]
    exact cap_sum fun l => hg l k l
  have ha : |eval x (applyVec (g z).dens (trace (g z).G) i)| ≤ 3 * (2 * (3 * (18*m))) := by
    simp only [applyVec, map_sum, map_mul]
    exact cap_sum fun k => cap_mul (hd i k) (ht k)
  rw [Metric.current, Pi.sub_apply, map_sub]
  exact (abs_sub _ _).trans ((add_le_add (hd.test (hg i)) ha).trans (le_of_eq (by ring)))

#print axioms connection
#print axioms d_connection
#print axioms ricci_entry
#print axioms density
#print axioms quadratic
#print axioms current
end Comparison
end Curvature
end ADM.Quantum.Motion

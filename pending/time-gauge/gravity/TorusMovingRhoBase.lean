import TorusMotionCurvature
import TorusMotionJoint

/-! # Scalar curvature increments at a moving reference metric

The input displacement includes all constant shears. The scale and the
momenta at the two endpoints are unrestricted in the strong chart.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Finset
open scoped Topology
open TorusAtlas (Atlas Ball frame)
open TorusAtlas.Local (JointAt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

/-- The second-order part of scalar curvature, with coefficients frozen
under the spatial derivatives. The volume factor is kept separate. -/
def LinearRic (J X : Tensor R) : R :=
  ∑ i, ∑ j, ∑ k, ∑ l, (J i k * J j l - J i j * J k l) *
    chart.d i (chart.d j (X k l))

/-- All four estimates for one pair, with completely unrestricted tests. -/
structure RhoPair {s c : ℝ} (u : Atlas s c) (d z : Input) (C ε : ℝ) : Prop where
  strong : L (rho (u.core d) - rho (u.core z)) ≤ C * H2 (frame (d.2.1 - z.2.1))
  weak : ∀ f : R, |avg (f * (rho (u.core d) - rho (u.core z)))| ≤
    C * (L f + W (grad chart f)) * H1 (frame (d.2.1 - z.2.1))
  mean : |avg (rho (u.core d) - rho (u.core z))| ≤ ε * H1 (frame (d.2.1 - z.2.1))
  principal : L ((rho (u.core d) - rho (u.core z)) -
    (g (u.core z)).v * LinearRic (g (u.core z)).b (frame (d.2.1 - z.2.1))) ≤
      C * H1 (frame (d.2.1 - z.2.1))

namespace Rho
variable {s c : ℝ} {u : Atlas s c} {d z : Input}

abbrev X (d z : Input) := frame (d.2.1 - z.2.1)

theorem metric_sub (hd : Ball s u.t d) (hz : Ball s u.t z) :
    (g (u.core d)).q - (g (u.core z)).q = X d z := by
  rw [u.metric, u.metric, u.X_eq hd, u.X_eq hz, add_sub_add_left_eq_sub, X, map_sub]

theorem h1 (A : Tensor R) : 0 ≤ H1 A := add_nonneg (M_nonneg A) (G_nonneg A)
theorem h2 (A : Tensor R) : 0 ≤ H2 A := add_nonneg (h1 A) (J_nonneg A)

#print axioms LinearRic
#print axioms RhoPair
#print axioms metric_sub
#print axioms h1
#print axioms h2
end Rho
end ADM.Quantum.Motion.Moving

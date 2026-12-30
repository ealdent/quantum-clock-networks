import TorusMovingScalarBase

/-! # Uniform estimates used in the moving scalar equation -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler Finset
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid scalar_polar)
open TorusLapse (Cap)
open TorusStaticKin (reduce)
open LatticeChart (scalarEq)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c ε η δ C K A : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {Y : Vec R} {f : R}

structure ScalarPair (u : Atlas s c) (d z : Input) (K ε : ℝ) : Prop where
  A : ∀ x, Cap x (scalarA u d z) ε
  dA : ∀ x r, Cap x (dT chart r (scalarA u d z)) ε
  strong : L (scalarD u d z) ≤ K*H2 (displacement d z)
  mean : |avg (scalarD u d z)| ≤ ε*H1 (displacement d z)
  weak : ∀ f, |avg (f * scalarD u d z)| ≤
    K*(L f + W (grad chart f))*H1 (displacement d z)
  shift : d.1 = z.1 → ∀ (f : R) {Y : Vec R} {δ : ℝ},
    (∀ x k, |eval x (Y k)| ≤ δ) →
    (∀ x r k, |eval x (chart.d r (Y k))| ≤ δ) →
    |avg (pair (momentum u d z) (lie chart Y (displacement d z)))| ≤
      K*δ*(W (grad chart f) +
        M (reduce (g (u.core z)).b (momentum u d z) f) + H1 (displacement d z))^2

structure ScalarSecant (u : Atlas s c) (d z d' z' : Input) (K : ℝ) : Prop where
  A : ∀ x, Cap x (scalarA u d z - scalarA u d' z') (K * (‖d-d'‖+‖z-z'‖))
  dA : ∀ x r, Cap x (dT chart r (scalarA u d z - scalarA u d' z'))
    (K * (‖d-d'‖+‖z-z'‖))
  strong : displacement d z = displacement d' z' →
    L (scalarD u d z - scalarD u d' z') ≤
      K*(‖d-d'‖+‖z-z'‖)*H2 (displacement d' z')

#print axioms ScalarPair
#print axioms ScalarSecant

end ADM.Quantum.Motion.Moving

import TorusMovingMinimum
import TorusMovingGauge

/-! # The relative energy and quantitative comparison on a scale slice -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Gauge Ball Coord frame)
open TorusLapse (Cap)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a ε η δ C K : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {X P B F : Tensor R} {f : R}

/-- Scaling the Bregman remainder makes the positive terms spatial averages
in the normalized metric. -/
def energy (u : Atlas s c) (d z : Input) := exp (-z.1) * gap u d z + shearGap d z

theorem energy_eq (b : Gauge u) (hd : Ball s u.t d) (hz : Ball s u.t z)
    (hp : ∀ᶠ e in 𝓝 z, e.1 = z.1 → 0 ≤ corrected b e z) (hr : d.1 = z.1) :
    energy u d z = corrected b d z := by
  rw [energy,gap_eq b hd hz hp hr,← mul_assoc,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,one_mul]
  rfl

theorem energy_self (u : Atlas s c) (z : Input) : energy u z z = 0 := by
  simp [energy,gap,shearGap,qGap,pGap]

structure Control (u : Atlas s c) (d z : Input) (K : ℝ) : Prop where
  pos : 0 ≤ energy u d z
  shear : shearGap d z ≤ K * energy u d z
  first : H1 (displacement d z) ≤ K * sqrt (energy u d z)
  weak : ∀ F : Tensor R, |avg (pair F (momentum u d z))| ≤ K * H1 F * sqrt (energy u d z)
  gauge : ∀ η : ℝ, 0 < η → ∃ f : R, avg f = 0 ∧
    L (LatticeExact.center (pair (g (u.core z)).q
      (reduce (g (u.core z)).b (momentum u d z) f))) ≤ η ∧
    M (reduce (g (u.core z)).b (momentum u d z) f) + W (grad chart f) ≤
      K * (sqrt (energy u d z) + η)

#print axioms energy_eq
#print axioms energy_self

end ADM.Quantum.Motion.Moving

import TorusClipShape

/-! # Rotation on a pair of real quadratures -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}

def spin (θ : ℝ) (v : Plane) : Plane := fun k =>
  if k = 0 then Real.cos θ * v 0 - Real.sin θ * v 1
  else Real.sin θ * v 0 + Real.cos θ * v 1

theorem spin_length (θ : ℝ) (v : Plane) : sqLength (spin θ v) = sqLength v := by
  simp [sqLength,spin]
  linear_combination ((v 0)^2 + (v 1)^2) * Real.sin_sq_add_cos_sq θ

theorem spin_scale (θ r : ℝ) (v : Plane) : spin θ (r • v) = r • spin θ v := by
  funext k
  simp only [spin,Pi.smul_apply,smul_eq_mul]
  split <;> ring

theorem spin_decode {S : Finset Site} (v : Point) (x : LatticeChart.Coord S) (i : ↥S) :
    LatticeChart.orbit v x i = spin (LocalHessian.phase i.val.1.val v) (x i) := by
  funext k
  fin_cases k
  · exact (LatticeCharge.rotate_sine v (LatticeChart.extend x) i.val).trans (by
      simp only [LatticeChart.extend_at x _ i.property]; rfl)
  · exact (LatticeCharge.rotate_cosine v (LatticeChart.extend x) i.val).trans (by
      simp only [LatticeChart.extend_at x _ i.property]; rfl)

#print axioms spin_length
#print axioms spin_decode

end ADM.Quantum.TorusAtlas.Clip

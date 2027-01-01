import SplitVolume
import SplitCovarianceADM

/-! # Positive volume densities under the sine stretch -/

noncomputable section
namespace ADM.Split.Finite.GNS.Stretch
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {a : ℝ} (ha : |a| < 1)

theorem σ_pos (f : R) (h : ∀ x, 0 < eval x f) (x : Point) : 0 < eval x (σ ha f) := by
  rw [σ_eval]
  exact h _

def pullVolume (ρ : Volume) : Volume :=
  Volume.pull (coords ha) (J_pos ha) (σ_pos ha) ρ

theorem pullVolume_val (ρ : Volume) : (pullVolume ha ρ).val = J a * σ ha ρ.val := rfl

theorem pullVolume_weight_sq (ρ : Volume) :
    (pullVolume ha ρ).weight ^ 2 = J a ^ 11 * σ ha (ρ.weight ^ 2) :=
  Volume.pull_weight_sq (coords ha) (J_pos ha) (σ_pos ha) ρ

theorem pullVolume_weight (ρ : Volume) :
    (pullVolume ha ρ).weight = (Volume.mk (J a) (J_pos ha)).weight * σ ha ρ.weight :=
  Volume.pull_weight (coords ha) (J_pos ha) (σ_pos ha) ρ

theorem pullVolume_eval (ρ : Volume) (x : Point) :
    eval x (pullVolume ha ρ).weight =
      Real.sqrt ((1 + a * Real.cos (x 0)) ^ 11) * eval (φ a x) ρ.weight := by
  rw [pullVolume_weight,map_mul,Volume.weight_eval,σ_eval]
  simp only [J_eval]

theorem pullVolume_flat : (pullVolume ha Volume.flat).val = J a := by
  rw [pullVolume_val,Volume.flat_val,map_one,mul_one]

theorem pullVolume_flat_ne (hne : a ≠ 0) : pullVolume ha Volume.flat ≠ Volume.flat := by
  intro e
  exact J_ne hne ((pullVolume_flat ha).symm.trans (congrArg Volume.val e))

#print axioms σ_pos
#print axioms pullVolume
#print axioms pullVolume_val
#print axioms pullVolume_weight_sq
#print axioms pullVolume_weight
#print axioms pullVolume_eval
#print axioms pullVolume_flat
#print axioms pullVolume_flat_ne

end ADM.Split.Finite.GNS.Stretch

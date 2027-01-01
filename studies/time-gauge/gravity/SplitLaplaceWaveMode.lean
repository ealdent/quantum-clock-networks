import SplitLaplaceWaveBase
import SplitDispWave
import SplitNyquistBand

/-! # The nearest-neighbor normal on actual periodic modes -/
noncomputable section
namespace ADM.Split.Laplace
open SplitLimit TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 970000
set_option maxRecDepth 3000
variable {n : ℕ} {k : ℤ}

open Dispersion (Nonalias cosMode cosMode_axial direction newSq)

/-- Independent phases for the metric and momentum profiles. -/
theorem edge_phases (hk : Nonalias n k) (δ ε a b : ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalEdge 1))).eval
      (direction (a • cosMode n k δ) (b • cosMode n k ε)) =
      (b^2 + newSq (mesh n) k * a^2) / 4 :=
  Dispersion.new_phases hk δ ε a b (along _ _ ((cosMode_axial _ _ _).smul _))

theorem edge_mode (hk : Nonalias n k) (δ a b : ℝ) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalEdge 1))).eval
      (direction (a • cosMode n k δ) (b • cosMode n k δ)) =
      (b^2 + newSq (mesh n) k * a^2) / 4 :=
  Dispersion.new_mode hk δ a b (along _ _ ((cosMode_axial _ _ _).smul _))

/-- Bounds on the evaluated coefficient throughout the nonaliasing principal band. -/
theorem edge_bounds (hk : Nonalias n k) (hb : |(k:ℝ) * mesh n| ≤ Real.pi) (δ ε a b : ℝ) :
    let y := (FlatPair.degree (diagStep n) 2 (grid n (normalEdge 1))).eval
      (direction (a • cosMode n k δ) (b • cosMode n k ε))
    (b^2 + 4/Real.pi^2 * (k:ℝ)^2 * a^2) / 4 ≤ y ∧
    y ≤ (b^2 + 35/8 * (k:ℝ)^2 * a^2) / 4 := by
  dsimp only
  rw [edge_phases hk]
  obtain ⟨h₁,h₂⟩ := Dispersion.newSq_bounds (mesh_pos n) hb
  constructor <;> gcongr

#print axioms edge_phases
#print axioms edge_mode
#print axioms edge_bounds
end ADM.Split.Laplace

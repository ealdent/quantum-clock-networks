import SplitAxialDataProbe
import SplitAxialDataContinuum

/-! The finite and smooth formulas agree exactly, including off the constraint surface. -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

theorem read_restrict_normal (n : ℕ) (p : ℝ) (v a b : R) (t : ℝ) (f : R) (x : Cell n) :
    read (restrict n (smoothGeneral p v a b t)) x (normal f) =
      sample n (val (smoothGeneral p v a b t) (normal f)) x := by
  rw [restrict_smoothGeneral, normal_value, val_normal]
  simp only [sample, map_mul, density_value]

theorem read_restrict_normalEdge (n : ℕ) (p : ℝ) (v a b : R) (t : ℝ) (f : R) (x : Cell n) :
    read (restrict n (smoothGeneral p v a b t)) x (Laplace.normalEdge f) =
      sample n (val (smoothGeneral p v a b t) (Laplace.normalEdge f)) x := by
  rw [edge_eq, ← read_restrict_normal, restrict_smoothGeneral, normalEdge_value, normal_value]

theorem smooth_admissible (p : ℝ) (a b : R) (t : ℝ) :
    Quantum.Admissible (metric (smooth p a b t)) := by
  rw [metric_smooth]
  exact Quantum.admissible (Quantum.flat 0)

/-- At the flat metric, the volume weight is one. -/
theorem flat_energy {z : Data} (h : metric z = delta) :
    Torus.flat.energy (state z) (minimal 0) = density chart (metric z) (momentum z) := by
  have hv : Torus.flat.v * Torus.flat.v = det Torus.flat.q := by
    change (1 : R) * 1 = det delta
    simp +decide [det, delta]
  rw [h]
  change _ = density chart Torus.flat.q (momentum z)
  rw [density_metric Torus.flat hv (momentum z) (momentum_sym z),
    show Torus.flat.v = 1 from rfl, one_pow, one_mul]
  rfl

theorem energy_iff {p : ℝ} (hp : p ≠ 0) (v a b : R) (t : ℝ) :
    Torus.flat.energy (state (smoothGeneral p v a b t)) (minimal 0) = 0 ↔
      t = 0 ∨ v = smoothTrace p a b := by
  rw [flat_energy (metric_smoothGeneral p v a b t), density_iff hp]

theorem smooth_energy {p : ℝ} (hp : p ≠ 0) (a b : R) (t : ℝ) :
    Torus.flat.energy (state (smooth p a b t)) (minimal 0) = 0 :=
  (energy_iff hp (smoothTrace p a b) a b t).mpr (Or.inr rfl)

/-- The ray leaves zero momentum for every nonzero scale. -/
theorem data_eq_diagStep_iff {p : ℝ} (hp : p ≠ 0) (a b : Cell n → ℝ) (t : ℝ) :
    data p a b t = diagStep n ↔ t = 0 := by
  refine ⟨fun h => ?_, fun ht => ht ▸ data_zero p a b⟩
  have he : t * p = 0 := congrFun h (0, (0,0), true)
  exact (mul_eq_zero.mp he).resolve_right hp

#print axioms tensor
#print axioms solve
#print axioms transverse
#print axioms general
#print axioms data
#print axioms Flat
#print axioms probe
#print axioms smoothTrace
#print axioms smoothGeneral
#print axioms smooth
#print axioms read_restrict_normal
#print axioms read_restrict_normalEdge
#print axioms smooth_admissible
#print axioms flat_energy
#print axioms energy_iff
#print axioms smooth_energy
#print axioms data_eq_diagStep_iff

end ADM.Split.AxialData

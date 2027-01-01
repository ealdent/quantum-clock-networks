import SplitAxialDataGrid
import SplitWickDomainData

/-! Smooth lapse separation on every finite grid. -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

open SplitWick SplitWick.Wave

/-- A real smooth lapse whose samples are supported on a single prescribed site.
The factor `count n` cancels the grid averaging convention. -/
def probe (x : Cell n) : R :=
  ∑ k ∈ Cube.modes (n+1), Cube.wave (node n x) k • Domain.wave k

theorem probe_value (x y : Cell n) :
    eval (node n y) (probe x) = if x = y then count n else 0 := by
  simp only [probe, map_sum, map_smul, smul_eq_mul, Domain.wave_eval, W.point_eq]
  exact Cube.orth (n := n + 1) x y

theorem grid_probe (x : Cell n) (z : Raw n) (e : E) :
    (grid n (.mul (.coeff (probe x)) e)).eval z = read z x e := by
  rw [eval_grid]
  change (count n)⁻¹ * (∑ y, read z y (.mul (.coeff (probe x)) e)) = _
  simp only [read_mul, read_coeff, probe_value, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, ↓reduceIte]
  rw [inv_mul_cancel_left₀ (count_pos n).ne']

theorem grid_all_iff (z : Raw n) (e : E) :
    (∀ f : R, (grid n (.mul (.coeff f) e)).eval z = 0) ↔
      ∀ x : Cell n, read z x e = 0 := by
  constructor
  · intro h x
    rw [← grid_probe x]
    exact h _
  · intro h f
    refine grid_zero_of_read (fun x => ?_)
    rw [read_mul, h, mul_zero]

theorem grid_normal_iff {p : ℝ} (hp : p ≠ 0) (v a b : Cell n → ℝ) (t : ℝ) :
    (∀ f : R, (grid n (normal f)).eval (general p v a b t) = 0) ↔
      t = 0 ∨ v = transverse p a b := by
  simp only [normal, grid_all_iff, read_add, (flat_general p v a b t).read_potential,
    add_zero, kinetic_iff hp]
  exact ⟨fun h => or_iff_not_imp_left.mpr (fun ht => funext (fun x => (h x).resolve_left ht)),
    fun h x => h.imp_right (fun h' => congrFun h' x)⟩

theorem grid_normalEdge_iff {p : ℝ} (hp : p ≠ 0) (v a b : Cell n → ℝ) (t : ℝ) :
    (∀ f : R, (grid n (Laplace.normalEdge f)).eval (general p v a b t) = 0) ↔
      t = 0 ∨ v = transverse p a b := by
  rw [← grid_normal_iff hp v a b t]
  simp only [Laplace.normalEdge, normal, grid_all_iff, read_add,
    (flat_general p v a b t).read_potential, (flat_general p v a b t).read_potentialEdge]

#print axioms probe_value
#print axioms grid_probe
#print axioms grid_all_iff
#print axioms grid_normal_iff
#print axioms grid_normalEdge_iff
end ADM.Split.AxialData

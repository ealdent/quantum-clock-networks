import SplitAxialShell

/-! # One set of nonlinear profiles solves all nodal tests and the continuum vacuum ADM constraints -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open Dispersion (Axial)
open Laplace (normalEdge)
open NodeShift (spatial DS)
variable {n : ℕ} {p t : ℝ} {a b v : Cell n → ℝ}

/-- A smooth profile dependent only on the longitudinal coordinate. -/
def Longitudinal (u : R) := ∀ x y : Point, x 0 = y 0 → eval x u = eval y u

theorem Longitudinal.grid {u : R} (hu : Longitudinal u) (n : ℕ) :
    Axial (sample n u) := by
  intro x y h
  apply hu
  simp [node,offset,lift,h]

theorem mode (k : ℤ) (δ : ℝ) : Longitudinal (Dispersion.cosProfile k δ) := by
  intro x y h
  change Real.cos ((k:ℝ) * x 0 + δ) = Real.cos ((k:ℝ) * y 0 + δ)
  rw [h]

variable {u w : R}

theorem all_grids (hp : p ≠ 0) (hu : Longitudinal u) (hw : Longitudinal w) (t : ℝ) (n : ℕ) :
    OnGrid (restrict n (smooth p u w t)) := by
  rw [restrict_smooth]
  exact onGrid hp (hu.grid n) (hw.grid n) _

/-- A density identity is unnecessary for the shift. The very same smooth
profile gives zero on every grid, hence zero for the continuum functional. -/
theorem continuum_shift (hu : Longitudinal u) (hw : Longitudinal w) (p t : ℝ) (X : Vec R) :
    (D X).continuum (smooth p u w t) = 0 := by
  rw [← NodeShift.continuum]
  refine tendsto_nhds_unique ((DS X).limit _) ?_
  apply tendsto_const_nhds.congr
  intro n
  change 0 = (spatial X).grid n (restrict n (smooth p u w t))
  rw [← eval_grid, restrict_smooth]
  exact (spatial_data p (hu.grid n) (hw.grid n) t X).symm

theorem full_vacuum (hp : p ≠ 0) (hu : Longitudinal u) (hw : Longitudinal w) (t : ℝ) :
    let z := state (smooth p u w t)
    (∀ f, Torus.flat.H z (minimal 0) Torus.cell f = 0) ∧
    (∀ X, Torus.flat.D z Torus.cell X = 0) := by
  constructor
  · intro f
    change avg (f * Torus.flat.energy (state _) (minimal 0)) = 0
    rw [smooth_energy hp, mul_zero,map_zero]
  intro X
  have h := continuum_shift hu hw p t X
  change avg (val _ (SplitADM.shift X)) = 0 at h
  rw [val_shift,metric_smooth] at h
  change avg (pair (momentum _) (lie chart X delta) + 0 * _) = 0
  rw [zero_mul,add_zero]
  exact h

#print axioms Longitudinal.grid
#print axioms mode
#print axioms all_grids
#print axioms continuum_shift
#print axioms full_vacuum

end ADM.Split.AxialData

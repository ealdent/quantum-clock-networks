import GowdyArealHilbertWaves
import GowdyOrbitLimitBase
import GowdyArealFree
import GowdyArealMass

/-! # Canonical covariance survives the spatial gauge projection -/
noncomputable section
namespace ADM.Gowdy.ArealHilbert
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory
open Weyl (Time)
open Physical (fixed Sector)
open Real
open scoped InnerProductSpace

variable (e : Sign)

open ArealFree
open ArealMass (M)

open ArealReduction (oscillators)

/-- One mode compressed to the translation-invariant subspace. -/
def probe (i : ℕ) (z : Weyl.Label) : fixed →L[ℂ] fixed :=
  fixed.orthogonalProjection.comp
    ((Physical.Local i z).toLinearIsometry.toContinuousLinearMap.comp fixed.subtypeL)

theorem probe_inner (i : ℕ) (z : Weyl.Label) (x y : fixed) :
    ⟪x,probe i z y⟫_ℂ = ⟪x.val,Physical.Local i z y.val⟫_ℂ :=
  Submodule.inner_orthogonalProjection_eq_of_mem_left _ _

theorem wave_projection (s t : Time) (x : Sector) :
    waves e s t (fixed.orthogonalProjection x) =
      fixed.orthogonalProjection (tower e s t x) := by
  apply ext_inner_right ℂ
  intro v
  obtain ⟨w,rfl⟩ := (waves e s t).surjective v
  rw [LinearIsometryEquiv.inner_map_map,Submodule.inner_orthogonalProjection_eq_of_mem_right,
    Submodule.inner_orthogonalProjection_eq_of_mem_right,waves_val,
    LinearIsometryEquiv.inner_map_map]

theorem reduced_transfer (a b : ℝ) (x : ArealReduction.Phase) (i : ℕ) (w : fixed) :
    let l := x.val.ell
    let V := waves e (time l a) (time l b)
    let y := ArealReduction.flow e.property (exp_pos a) (exp_pos b) x
    V (probe i (oscillators x.val.data i) w) =
      probe i (oscillators y.val.data i) (V w) := by
  intro l V y
  change V (fixed.orthogonalProjection (Physical.Local i (oscillators x.val.data i) w.val)) =
    fixed.orthogonalProjection (Physical.Local i (oscillators y.val.data i) (V w).val)
  unfold V
  rw [wave_projection,waves_val]
  exact congrArg (fun z => fixed.orthogonalProjection z) (implements e a b x i w.val)

#print axioms probe_inner
#print axioms wave_projection
#print axioms reduced_transfer

end ADM.Gowdy.ArealHilbert

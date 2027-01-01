import GowdyOrbitReadRay

/-! # A transported yes or no effect on the physical history space -/
noncomputable section
namespace ADM.Gowdy.OrbitRead
open Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Physical History
open Weyl (Time)
open scoped InnerProductSpace ComplexConjugate
variable {s T : Time} {v : fixed}


def history (s : Time) (v : fixed) : Space := (atArea s).symm v

theorem history_unit (s : Time) (hv : ‖v‖ = 1) : ‖history s v‖ = 1 := by
  rw [history,LinearIsometryEquiv.norm_map,hv]

theorem value (s T : Time) (v : fixed) : atArea T (history s v) = evolve s T v := by
  rw [←transition s T,history,LinearIsometryEquiv.apply_symm_apply]

/-- Ask for the transported reference ray at area T. -/
def selectRay (s T : Time) (v : fixed) : Space →L[ℂ] Space :=
  gowdy.observable (Real.log T.val) (ray (evolve s T v))

theorem select_read (s T : Time) (v : fixed) (z : Space) :
    atArea T (selectRay s T v z) = ray (evolve s T v) (atArea T z) :=
  gowdy.read_observable _ _ z

theorem select_idem (s T : Time) (hv : ‖v‖ = 1) (z : Space) :
    selectRay s T v (selectRay s T v z) = selectRay s T v z := by
  apply (atArea T).injective
  rw [select_read,select_read,ray_idem (by rw [LinearIsometryEquiv.norm_map,hv])]

theorem select_inner (s T : Time) (v : fixed) (z w : Space) :
    ⟪selectRay s T v z,w⟫_ℂ = ⟪z,selectRay s T v w⟫_ℂ := by
  rw [←(atArea T).inner_map_map (selectRay s T v z) w,
    ←(atArea T).inner_map_map z (selectRay s T v w),select_read,select_read,ray_inner]

theorem select_commutes (s T : Time) (v : fixed) (a : ℝ) (x : Kin fixed) :
    let B := gowdy.lifted (Real.log T.val) (ray (evolve s T v))
    B (gowdy.W a x) = gowdy.W a (B x) :=
  gowdy.lifted_commutes _ _ _ _

theorem select_descends (s T : Time) (v : fixed) (x : tests fixed) :
    selectRay s T v (gowdy.classOf x) =
      gowdy.classOf (gowdy.applyTest (Real.log T.val) (ray (evolve s T v)) x) :=
  gowdy.observable_descends _ _ x

theorem select_born (s T : Time) (hv : ‖v‖ = 1) (x : fixed) :
    ‖selectRay s T v (history s x)‖^2 = ‖⟪v,x⟫_ℂ‖^2 := by
  rw [←(atArea T).norm_map (selectRay s T v _),select_read,value,
    ray_born (by rw [LinearIsometryEquiv.norm_map,hv]),LinearIsometryEquiv.inner_map_map]

theorem select_certain (s T : Time) (hv : ‖v‖ = 1) :
    ‖selectRay s T v (history s v)‖^2 = 1 := by
  rw [select_born s T hv,inner_self_eq_norm_sq_to_K,hv]
  simp

#print axioms history_unit
#print axioms value
#print axioms select_read
#print axioms select_idem
#print axioms select_inner
#print axioms select_commutes
#print axioms select_descends
#print axioms select_born
#print axioms select_certain

end ADM.Gowdy.OrbitRead

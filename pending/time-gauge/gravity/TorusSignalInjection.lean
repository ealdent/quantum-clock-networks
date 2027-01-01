import TorusSignalDirections
import TorusAtlasCompare
import TorusResponsePressure

/-! # Lift one finite momentum and an arbitrary reference shear to the weak chart -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site idx)
open TorusAtlas (weaken includeFinite)
open LatticeChart (unitCoord)
open TorusModuli (Hom Input)
variable {s c : ℝ} {S : Finset Site}

def inject (S : Finset Site) := weaken.comp (includeFinite S)

def shearDir (a : Hom) : TorusAtlas.State := weaken (0,(a,0),0)

def momentumDir (j : Site) (b : Fin 2) : TorusAtlas.State := weaken (0,0,TorusAtlas.wave j b)

theorem include_origin (S : Finset Site) (r : ℝ) : includeFinite S (r,0,0) = (r,0,0) := by
  simp [TorusAtlas.includeFinite_apply]

theorem inject_origin (S : Finset Site) (r : ℝ) : inject S (r,0,0) = (r,0,0) := by
  rw [inject,ContinuousLinearMap.comp_apply,include_origin,TorusAtlas.weaken_apply]
  have hz : LatticeAtlas.lighter 0 = 0 := by ext i; simp [LatticeAtlas.lighter_apply]
  simp [hz]

theorem inject_shear (S : Finset Site) (a : Hom) :
    inject S (0,(a,0),0) = shearDir a := by
  rw [inject,ContinuousLinearMap.comp_apply,TorusAtlas.includeFinite_apply,shearDir]
  simp
  rfl

theorem inject_momentum (i : ↥S) (b : Fin 2) :
    inject S (0,0,(0,unitCoord i b)) = momentumDir i.val b := by
  have hk : TorusAtlas.keep S (TorusAtlas.tone i.val b) = TorusAtlas.tone i.val b := by
    ext n
    rw [TorusAtlas.keep_apply,TorusAtlas.tone_apply]
    by_cases h : n = idx i.val b
    · subst n
      rw [show LatticeAtlas.site (idx i.val b) = i.val from rfl, if_pos i.property]
    · simp [h]
  have he : TorusAtlas.cutoff S (0,0,TorusAtlas.wave i.val b) = (0,0,TorusAtlas.wave i.val b) := by
    simp [TorusAtlas.cutoff_apply,TorusAtlas.wave,hk]
  rw [TorusAtlas.cutoff_eq,ContinuousLinearMap.comp_apply] at he
  have hp : TorusAtlas.project S (0,0,TorusAtlas.wave i.val b) = (0,0,(0,unitCoord i b)) := by
    change (0,TorusAtlas.projectCoord S 0,TorusAtlas.projectCoord S (TorusAtlas.wave i.val b)) = _
    rw [map_zero,TorusAtlas.project_wave i.property]
  rw [hp] at he
  exact congrArg weaken he

theorem shearDir_sum (a : Hom) : ∑ g, a g • weaken (0,TorusAtlas.shearUnit g,0) =
    shearDir a := by
  simp_rw [← map_smul]
  rw [← map_sum,shearDir]
  congr 1
  ext i <;> simp [TorusAtlas.shearUnit,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,
    Pi.single_apply]

#print axioms inject_momentum
#print axioms shearDir_sum
end ADM.Quantum.AntiWick.Infinite.Signal

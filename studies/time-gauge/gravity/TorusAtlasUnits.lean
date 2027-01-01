import TorusAtlasForce

/-! # Honest unit directions for physical amplitudes -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

open LatticeAtlas (envelope_pos)
open LatticeChart (unitCoord)
variable {S : Finset Site}

def tone (i : Site) (b : Fin 2) : Sequence :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun j => if j = idx i b then (envelope (idx i b))⁻¹ else 0) (envelope (idx i b))⁻¹ (by
      intro j
      dsimp only
      split
      · exact le_of_eq (Real.norm_of_nonneg (inv_pos.mpr (envelope_pos _)).le)
      · rw [norm_zero]
        exact (inv_pos.mpr (envelope_pos _)).le)

def wave (i : Site) (b : Fin 2) : Coord := (0,tone i b)

def shearUnit (i : Fin 5) : Coord := (Pi.single i 1,0)

theorem tone_apply (i : Site) (b : Fin 2) (j : Index) :
    tone i b j = if j = idx i b then (envelope (idx i b))⁻¹ else 0 := rfl

theorem norm_wave (i : Site) (b : Fin 2) : ‖wave i b‖ ≤ (envelope (idx i b))⁻¹ := by
  have h := (inv_pos.mpr (envelope_pos (idx i b))).le
  rw [wave,Prod.norm_def,norm_zero,max_le_iff]
  refine ⟨h,(BoundedContinuousFunction.norm_le h).mpr ?_⟩
  intro j
  rw [tone_apply]
  split
  · exact le_of_eq (Real.norm_of_nonneg h)
  · rwa [norm_zero]

theorem tone_coeff (i : Site) (b : Fin 2) (j : Index) :
    coefficient (tone i b) j = if j = idx i b then 1 else 0 := by
  rw [coefficient,tone_apply]
  split
  · subst j
    exact mul_inv_cancel₀ (envelope_pos _).ne'
  · rw [mul_zero]

theorem project_wave {i : Site} (hi : i ∈ S) (b : Fin 2) :
    projectCoord S (wave i b) = (0,unitCoord ⟨i,hi⟩ b) := by
  refine Prod.ext rfl ?_
  funext j a
  change coefficient (tone i b) (idx j.val a) = unitCoord ⟨i,hi⟩ b j a
  rw [tone_coeff]
  have he : idx j.val a = idx i b ↔ j = (⟨i,hi⟩:↥S) ∧ a = b := by
    simp [Subtype.ext_iff,idx,← and_assoc,Prod.ext_iff]
  simp only [he]
  by_cases e : a = b <;> simp [unitCoord,e]

theorem project_shear (S : Finset Site) (i : Fin 5) :
    projectCoord S (shearUnit i) = (Pi.single i 1,0) := by
  change ((Pi.single i 1:Hom),finiteModes S 0) = _
  rw [map_zero]

theorem test_wave (y : TorusModuli.Coord S) (i : Site) (b : Fin 2) :
    TorusModuli.coordPair y (projectCoord S (wave i b)) =
      LatticeChart.extend y.2 (idx i b) := by
  by_cases hi : i ∈ S
  · rw [project_wave hi,LatticeChart.extend_at _ _ hi]
    have h (j : ↥S) (a : Fin 2) :
        TorusModuli.coordPair y (0,unitCoord j a) = y.2 j a := by
      rw [TorusModuli.coordPair,LatticeChart.coordinate_sum]
      fin_cases a <;> simp [unitCoord,mul_ite]
    exact h _ _
  · have hz : projectCoord S (wave i b) = 0 := by
      refine Prod.ext rfl ?_
      funext j a
      change coefficient (tone i b) (idx j.val a) = 0
      have hn : idx j.val a ≠ idx i b := by
        intro h
        have e : j.val = i := congrArg LatticeAtlas.site h
        exact hi (e ▸ j.property)
      rw [tone_coeff,if_neg hn]
    rw [hz,TorusModuli.coordPair,LatticeChart.coordinate_sum]
    simp [LatticeChart.extend,idx,hi]

theorem test_shear (y : TorusModuli.Coord S) (i : Fin 5) :
    TorusModuli.coordPair y (projectCoord S (shearUnit i)) = y.1 i := by
  rw [project_shear,TorusModuli.coordPair,LatticeChart.coordinate_sum]
  simp [Pi.single_apply]

#print axioms norm_wave
#print axioms test_wave
#print axioms test_shear
end ADM.Quantum.TorusAtlas

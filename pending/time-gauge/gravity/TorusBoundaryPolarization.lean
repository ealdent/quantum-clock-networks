import TorusBoundaryMixed

/-! # Pass the signal to individual polarization entries -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open TensorForm (Ray)
open LatticeChart (unitCoord)
open ScaleTT (rayCosine)
open AntiWick.Infinite.Signal (inject_momentum momentumDir)

theorem inject_position (i : ↥S) (b : Fin 2) :
    inject S (0,(0,unitCoord i b),0) = weaken (0,wave i.val b,0) := by
  have hk : TorusAtlas.keep S (TorusAtlas.tone i.val b) = TorusAtlas.tone i.val b := by
    ext n
    rw [TorusAtlas.keep_apply,TorusAtlas.tone_apply]
    by_cases h : n = idx i.val b
    · subst n
      rw [show LatticeAtlas.site (idx i.val b) = i.val from rfl, if_pos i.property]
    · simp [h]
  have he : TorusAtlas.cutoff S (0,TorusAtlas.wave i.val b,0) = (0,TorusAtlas.wave i.val b,0) := by
    simp [TorusAtlas.cutoff_apply,TorusAtlas.wave,hk]
  rw [TorusAtlas.cutoff_eq,ContinuousLinearMap.comp_apply] at he
  have hp : TorusAtlas.project S (0,TorusAtlas.wave i.val b,0) = (0,(0,unitCoord i b),0) := by
    change (0,TorusAtlas.projectCoord S (TorusAtlas.wave i.val b),TorusAtlas.projectCoord S 0) = _
    rw [map_zero,TorusAtlas.project_wave i.property]
  rw [hp] at he
  exact congrArg weaken he


def P (i : Site) : State := momentumDir i 1
def Q (i : Site) : State := weaken (0,wave i 1,0)

def spans {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (B : Fin 2 → E) := ∃ α β : ℝ, v = α • B 0 + β • B 1

theorem p_span (r : Ray) (h : ∀ j : Fin 2, (r,j) ∈ S) (A : Tensor ℝ) :
    spans (fromP (S:=S) (0,rayCosine r h A)) (fun j => P (r,j)) := by
  unfold P
  refine ⟨ADM.pair (LatticeTT.pol r.val 0) A / 2, ADM.pair (LatticeTT.pol r.val 1) A / 2, ?_⟩
  dsimp only
  rw [← show inject S (0,0,(0,unitCoord ⟨(r,0),h 0⟩ 1)) = momentumDir (r,0) 1 from inject_momentum ⟨(r,0),h 0⟩ _,
      ← show inject S (0,0,(0,unitCoord ⟨(r,1),h 1⟩ 1)) = momentumDir (r,1) 1 from inject_momentum ⟨(r,1),h 1⟩ _]
  simp only [fromP,← map_smul,← map_add,Prod.smul_mk,smul_zero,Prod.mk_add_mk,zero_add,rayCosine]

theorem q_span (r : Ray) (h : ∀ j : Fin 2, (r,j) ∈ S) (A : Tensor ℝ) :
    spans (fromQ (S:=S) (0,rayCosine r h A)) (fun j => Q (r,j)) := by
  unfold Q
  refine ⟨ADM.pair (LatticeTT.pol r.val 0) A / 2, ADM.pair (LatticeTT.pol r.val 1) A / 2, ?_⟩
  dsimp only
  rw [← show inject S (0,(0,unitCoord ⟨(r,0),h 0⟩ 1),0) = weaken (0,wave (r,0) 1,0) from inject_position ⟨(r,0),h 0⟩ _,
      ← show inject S (0,(0,unitCoord ⟨(r,1),h 1⟩ 1),0) = weaken (0,wave (r,1) 1,0) from inject_position ⟨(r,1),h 1⟩ _]
  simp only [fromQ,← map_smul,← map_add,Prod.smul_mk,smul_zero,Prod.mk_add_mk,zero_add,rayCosine]

#print axioms inject_position
#print axioms p_span
#print axioms q_span

end ADM.Quantum.TorusAtlas.Clip.Boundary

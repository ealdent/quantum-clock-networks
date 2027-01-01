import TorusMovingUniqueBound
import TorusMovingUniqueChain
import TorusMovingFlowRegular
import TorusOrbitBoundStrong

/-! # Linear weak solutions in the moving chart -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken)
open TorusAtlas.Clip (Window domain mem_compactSet)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε ε' D C K P t : ℝ} {u : Atlas s c}
  {d z v : Input} {γ η : ℝ → Input}

open TorusAtlas (wave frame frame_read)
open TorusAtlas.Project (readout readout_eq)

/-- Only scalar linear observations of the weakened path need be differentiable.
The Hamilton equation is required only for those linear observations whose
pairing against the modewise vector field converges. No norm derivative of the
path or representing tangent vector is included. -/
structure WeakPath (u : Atlas s c) (a T : ℝ) (η : ℝ → Input) : Prop where
  inside : ∀ t, |t| ≤ T → η t ∈ domain s a
  scale : ∀ t, |t| ≤ T → (η t).1 = s+t
  scalar : ∀ t, |t| ≤ T → ∀ L : Differential,
    DifferentiableAt ℝ (fun r => L (weaken (η r))) t
  motion : ∀ t, |t| ≤ T → ∀ L : Differential,
    Summable (fun i : Site => ∑ k : Fin 2,
      dar (L.comp weaken) (clockJet u (η t)) (wave i k) (wave i k)) →
    deriv (fun r => L (weaken (η r))) t =
      L unitTime + plainDar (L.comp weaken) (clockJet u (η t))

private theorem tested_tangent (hr : TorusAtlas.Homogeneous.Rate u z v) :
    TangentChart u z v.2.1 v.2.2 := by
  have e (b : Coord) (i : TensorForm.Index) :
      readout (frame b) i = LatticeAtlas.coefficient b.2 i := by
    rw [readout_eq,TensorForm.amplitude,frame_read]
  exact ⟨fun g => (hr.shear g).1,fun g => (hr.shear g).2,
    fun i => (e _ i).symm.trans (hr.position.2 i),
    fun i => (e _ i).symm.trans (hr.momentum.2 i)⟩

namespace Segment
variable (q : Segment u a T ε γ)
include q

/-- Genuine solutions of the full chart equations pass all linear tests. -/
theorem weak_path : WeakPath u a T γ := by
  have hj (r : ℝ) (hr : |r| ≤ T) (L : Differential) :
      HasDerivAt (fun τ => L (weaken (γ τ)))
        (L unitTime + plainDar (L.comp weaken) (clockJet u (γ r))) r := by
    obtain ⟨_,v,hv,he⟩ := q.solution r (q.in_time hr)
    have hb : weaken v = unitTime + weaken (0,v.2.1,v.2.2) := by
      have hu : weaken (1,0,0) = unitTime := by
        change ((1:ℝ),TorusAtlas.weakCoord 0,TorusAtlas.weakCoord 0) = _
        rw [map_zero]
        rfl
      rw [← hu,← map_add]
      congr 1
      exact Prod.ext (by simp [he.scale]) (by change v.2 = 0 + v.2; rw [zero_add])
    have hd := L.hasFDerivAt.comp_hasDerivAt r (weaken.hasFDerivAt.comp_hasDerivAt r hv)
    rw [hb,map_add] at hd
    rw [(tested_tangent he).action]
    exact hd
  exact ⟨fun _ hr => q.in_domain hr,fun _ hr => q.scale_at hr,
    fun r hr L => (hj r hr L).differentiableAt,fun r hr L _ => (hj r hr L).deriv⟩

/-- The non-linear detector derivative follows from the linear tests.
The series used in its evaluation converges by regularity of the reference. -/
theorem tested_derivative (w : Window u a) (h : WeakPath u a T η) (ht : |t| ≤ T) :
    HasDerivAt (fun r => detector u T ε γ (weaken (η r)))
      (partialTime (detector u T ε γ) (weaken (η t)) +
        plainDar (energyJet (detector u T ε γ) (weaken (η t))) (clockJet u (η t))) t := by
  let e := detector u T ε γ
  let L := fderiv ℝ e (weaken (η t))
  have hd := h.inside _ ht
  have hs : Summable (fun i : Site => ∑ k : Fin 2,
      dar (L.comp weaken) (clockJet u (η t)) (wave i k) (wave i k)) := by
    refine ((q.regular w).summable w hd (mem_compactSet hd) 0 0).congr ?_
    intro i
    simp only [waveDar,waveVector_zero w.pos]
    rfl
  change HasDerivAt _ (L unitTime + plainDar (L.comp weaken) (clockJet u (η t))) t
  rw [← h.motion t ht L hs]
  exact weak_chain (y:=fun r => weaken (η r))
    (A:=fun M => deriv (fun r => M (weaken (η r))) t)
    (fun M => (h.scalar _ ht M).hasDerivAt)
    ((q.detector_smooth w (mem_compactSet hd)).differentiableAt (by norm_num)).hasFDerivAt

#print axioms weak_path
#print axioms tested_derivative

end Segment
end ADM.Quantum.Motion.Moving

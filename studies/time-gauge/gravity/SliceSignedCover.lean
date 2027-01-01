import SliceSignedGraph
import SliceSignedReconstruct

/-! # Three coordinate planes cover the six metric directions -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Cone

def axes (i j : Fin 3) : (ℝ × ℝ) →L[ℝ] Cov :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (axisCov i) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (axisCov j)

theorem axes_apply (i j : Fin 3) (v : ℝ × ℝ) (x : X) :
    axes i j v x = v.1 * x i + v.2 * x j := rfl

theorem axes_inj {i j : Fin 3} (h : i ≠ j) : Function.Injective (axes i j) := by
  intro x y he
  have h₁ := congrArg (fun l : Cov => l (fun k => if k = i then 1 else 0)) he
  have h₂ := congrArg (fun l : Cov => l (fun k => if k = j then 1 else 0)) he
  apply Prod.ext
  · simpa [axes_apply,h.symm] using h₁
  · simpa [axes_apply,h] using h₂

theorem cover_ray (i j : Fin 3) :
    ∃ k l : Fin 3, k < l ∧ ∃ v, axes k l v = ray i j := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact ⟨i,j,h,(1,1),by simp [axes,ray]⟩
  · obtain ⟨k,hk⟩ := exists_ne i
    rcases hk.lt_or_gt with hi | hi
    · refine ⟨k,i,hi,(0,2),?_⟩
      simp [axes,ray,two_smul]
    · refine ⟨i,k,hi,(2,0),?_⟩
      simp [axes,ray,two_smul]
  · exact ⟨j,i,h,(1,1),by simp [axes,ray,add_comm]⟩
#print axioms axes_apply
#print axioms axes_inj
#print axioms cover_ray

end Signed

end ADM.Slice

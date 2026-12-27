import Formal.ClockPortAverageKernel

/-!
Compare two inputs by the difference of their permutation matrix coefficients. The invariant observable acts symmetrically on the resulting finite vectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}
variable {r s u v : (I → X) → ℂ} {p q : Equiv.Perm I}

def transform (r s u v : (I → X) → ℂ) (p : Equiv.Perm I) :=
  dot (permute p r) u - dot (permute p s) v

theorem paired (r s u v a b : (I → X) → ℂ) :
    dot (transform r s u v) (transform r s a b) =
      dot u (kernel r r *ᵥ a) - dot u (kernel r s *ᵥ b)
      - dot v (kernel s r *ᵥ a) + dot v (kernel s s *ᵥ b) := by
  rw [pairing,pairing,pairing,pairing,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [transform,map_sub,dual]
  ring

theorem exchange (h : Fixed (group X I) R) (k : R.IsHermitian) (r s u v a b : (I → X) → ℂ) :
    dot (transform r s (R *ᵥ u) (R *ᵥ v)) (transform r s a b) =
      dot (transform r s u v) (transform r s (R *ᵥ a) (R *ᵥ b)) := by
  simp only [paired,transfer h k]

theorem sub (r s u v a b : (I → X) → ℂ) :
    transform r s (u-a) (v-b) = transform r s u v - transform r s a b := by
  funext p
  simp only [transform,Pi.sub_apply,dot_sub_r]
  ring

structure Observable (R : Mat (I → X)) : Prop where
  fixed : Fixed (group X I) R
  herm : R.IsHermitian
  cube : R*R*R=R

theorem contraction (h : Observable R) (r s u v : (I → X) → ℂ) :
    weight (transform r s (R *ᵥ u) (R *ᵥ v)) ≤ weight (transform r s u v) := by
  have a := exchange h.fixed h.herm r s
  have b (x : (I → X) → ℂ) : R *ᵥ (R *ᵥ (R *ᵥ x)) = R *ᵥ x := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h.cube]
  have e : dot (transform r s (u - R *ᵥ (R *ᵥ u)) (v - R *ᵥ (R *ᵥ v)))
      (transform r s (u - R *ᵥ (R *ᵥ u)) (v - R *ᵥ (R *ᵥ v))) =
      dot (transform r s u v) (transform r s u v) -
      dot (transform r s (R *ᵥ u) (R *ᵥ v)) (transform r s (R *ᵥ u) (R *ᵥ v)) := by
    rw [sub,dot_sub_l,dot_sub_r,dot_sub_r,a,a,a,b,b,a]
    ring
  rw [dot_self,dot_self,dot_self,← Complex.ofReal_sub,Complex.ofReal_inj] at e
  exact sub_nonneg.mp (e ▸ weight_nn _)

end ClockNetwork.PortAverage

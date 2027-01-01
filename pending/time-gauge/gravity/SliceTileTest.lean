import SliceTileRealizes
import SliceLocalFormPrice

/-! # The full family passes the one-input lower-bound test -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
open Pair LocalAction.Torus
open Reduction (Fixed)
open scoped InnerProduct Real
variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {G : ℝ → Op E} {J : E →ₗᵢ[ℂ] F} {T : X → F →ₗᵢ[ℂ] F}
  {A : ℝ → ℝ → X → Op F} {D M δ r t : ℝ} {x y : X}

open ContinuousLinearMap LocalForm

def output (J : E →ₗᵢ[ℂ] F) (A : ℝ → ℝ → X → Op F)
    (t d : ℝ) (x : X) (v : E) := A d t x (J v)

theorem Realizes.forms (h : Realizes J T A G D M)
    (hd : 0 < δ) (hu : δ ≤ 1) (hs : max δ |r-t| < chord x y) (v : E) :
    ⟪A δ r x (J v),A δ t y (J v)⟫_ℂ = ⟪A δ t y (J v),A δ r x (J v)⟫_ℂ := by
  have hz := congrArg (fun B : Op E => ⟪v,B v⟫_ℂ) (h.cone hd hu hs)
  dsimp only at hz
  rw [compress_apply,adjoint_inner_right,zero_apply,inner_zero_right] at hz
  apply sub_eq_zero.mp
  rw [← Reduction.comm_form (h.self _ _ _) (h.self _ _ _)]
  exact hz

theorem Realizes.exact (h : Realizes J T A G D M)
    (hd : 0 < δ) (hu : δ ≤ 1) (hr : |r| ≤ D) (ht : |t| ≤ D) (he : |r-t| ≤ δ)
    (v : E) :
    Match J T (fun x => output J A r δ x v) (output J A t δ 0 v)
      (G r v) (G t v) 1 δ 0 0 := by
  refine Match.of_exact ?_ ?_ ?_ ?_
  · intro d x
    rw [output,output,h.covariant,h.fixed.stable]
  · intro x hs
    exact h.forms hd hu (by rwa [max_eq_left he,← one_mul δ]) v
  · rw [output,← compress_apply,h.read hd hu hr]
  · rw [output,← compress_apply,h.read hd hu ht]

theorem Realizes.localOn (h : Realizes J T A G D M)
    {S : Set ℝ} (hS : ∀ r ∈ S, |r| ≤ D) (v : E) :
    LocalOn J T G (output J A) 1 0 0 S v := by
  intro r hr
  have he : ∀ᶠ t : ℝ in 𝓝[≠] r, |t-r| ≤ 1 :=
    ((show ContinuousAt (fun t : ℝ => |t-r|) r by fun_prop).eventually
      (ge_mem_nhds (show |r-r| < 1 by simp))).filter_mono nhdsWithin_le_nhds
  filter_upwards [he,self_mem_nhdsWithin] with t ht hne ht'
  exact h.exact (abs_pos.mpr (sub_ne_zero.mpr (show t ≠ r from hne))) ht
    (hS r hr) (hS t ht') (abs_sub_comm r t).le v
#print axioms Realizes.forms
#print axioms Realizes.exact
#print axioms Realizes.localOn

end Mesh

end ADM.Slice

import DeSitterBurstBase

/-! # Synthesis of both opposite circular triples in the fixed Hilbert space -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Burst


variable (e : Catalog) (c t : ℝ) (B : Ordered e → ℂ)

def term (g : Ordered e) : fixed e :=
  B g • (g.val.excited e c t - g.val.opposite e c t)

def synth : fixed e := ∑' g, term e c t B g

theorem hasSum (h : Summable (fun g => ‖B g‖^2)) :
    HasSum (term e c t B) (synth e c t B) := by
  have hp : Summable (fun g : Ordered e => B g • g.val.excited e c t) :=
    ((plus e c t).orthogonalFamily.summable_iff_norm_sq_summable B).mpr h
  have hm : Summable (fun g : Ordered e => B g • g.val.opposite e c t) :=
    ((minus e c t).orthogonalFamily.summable_iff_norm_sq_summable B).mpr h
  apply Summable.hasSum
  unfold term
  simpa only [smul_sub] using hp.sub hm

theorem inner_positive [DecidableEq (Ordered e)] (g h : Ordered e) :
    ⟪g.val.excited e c t,term e c t B h⟫_ℂ = if g = h then B h else 0 := by
  rw [term,inner_smul_right,inner_sub_right,disjoint,sub_zero,
    orthonormal_iff_ite.mp (plus e c t)]
  split <;> simp

theorem inner_negative [DecidableEq (Ordered e)] (g h : Ordered e) :
    ⟪g.val.opposite e c t,term e c t B h⟫_ℂ = if g = h then -B h else 0 := by
  rw [term,inner_smul_right,inner_sub_right,
    ← inner_conj_symm (g.val.opposite e c t) (h.val.excited e c t),disjoint,map_zero,zero_sub,
    orthonormal_iff_ite.mp (minus e c t)]
  split <;> simp

theorem coefficient_of {x : fixed e} (hs : HasSum (term e c t B) x) (g : Ordered e) :
    ⟪g.val.excited e c t,x⟫_ℂ = B g := by
  classical
  have hm := hs.mapL (innerSL ℂ (g.val.excited e c t))
  change HasSum (fun j => ⟪g.val.excited e c t,term e c t B j⟫_ℂ)
    ⟪g.val.excited e c t,x⟫_ℂ at hm
  rw [← hm.tsum_eq,tsum_eq_single g]
  · rw [inner_positive,if_pos rfl]
  · intro j hj; rw [inner_positive,if_neg (Ne.symm hj)]

theorem opposite_of {x : fixed e} (hs : HasSum (term e c t B) x) (g : Ordered e) :
    ⟪g.val.opposite e c t,x⟫_ℂ = -B g := by
  classical
  have hm := hs.mapL (innerSL ℂ (g.val.opposite e c t))
  change HasSum (fun j => ⟪g.val.opposite e c t,term e c t B j⟫_ℂ)
    ⟪g.val.opposite e c t,x⟫_ℂ at hm
  rw [← hm.tsum_eq,tsum_eq_single g]
  · rw [inner_negative,if_pos rfl]
  · intro j hj; rw [inner_negative,if_neg (Ne.symm hj)]

theorem necessary {x : fixed e} (h : ∀ g : Ordered e, ⟪g.val.excited e c t,x⟫_ℂ = B g) :
    Summable (fun g => ‖B g‖^2) ∧ (∑' g, ‖B g‖^2) ≤ ‖x‖^2 := by
  simpa only [h] using And.intro ((plus e c t).inner_products_summable x)
    ((plus e c t).tsum_inner_products_le x)

theorem iff_square :
    Summable (term e c t B) ↔ Summable (fun g => ‖B g‖^2) :=
  ⟨fun hs => (necessary e c t B (coefficient_of e c t B hs.hasSum)).1,
    fun h => (hasSum e c t B h).summable⟩

theorem coefficient (h : Summable (fun g => ‖B g‖^2)) (g : Ordered e) :
    ⟪g.val.excited e c t,synth e c t B⟫_ℂ = B g :=
  coefficient_of e c t B (hasSum e c t B h) g

theorem opposite_coefficient (h : Summable (fun g => ‖B g‖^2)) (g : Ordered e) :
    ⟪g.val.opposite e c t,synth e c t B⟫_ℂ = -B g :=
  opposite_of e c t B (hasSum e c t B h) g

#print axioms hasSum
#print axioms iff_square
#print axioms coefficient
#print axioms opposite_coefficient
#print axioms necessary

end Burst

end ADM.Quantum.HJ.Flow.DeSitter.Torus

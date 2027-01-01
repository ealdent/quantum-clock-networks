import DeSitterWickParityBasis
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! # The cubic interaction reverses particle parity on its operator domain -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


variable (e : Catalog) (c t : ℝ) (B : Coeffs e)

theorem parity_channel (w : Balanced e) (l : Channel e) :
    parity e c t (ampEntry e B w l • prepared e c t (dest e w l)) =
      (-paritySign w.val) • ampEntry e B w l • prepared e c t (dest e w l) := by
  rw [map_smul,parity_prepared,smul_comm (-paritySign w.val)]
  by_cases h : ladder e l.1.val l.2.2 l.2.1 w.val = 0
  · simp [ampEntry,scalar,h]
  · have he : paritySign (dest e w l).val = -paritySign w.val := by
      rw [dest,dif_neg h]
      exact sign_target _ _ _ _ _ h
    rw [he]

theorem hit_expansion (w : Balanced e) (g : Ordered e) :
    hit e c t B g w = ∑ j : Signs, ∑ q : Bool,
      ampEntry e B w (g,j,q) • prepared e c t (dest e w (g,j,q)) := by
  simp only [basis_entry,← map_sum,hit]
  congr 1

theorem parity_hit (w : Balanced e) (g : Ordered e) :
    parity e c t (hit e c t B g w) = (-paritySign w.val) • hit e c t B g w := by
  simp only [hit_expansion,map_sum,parity_channel,Finset.smul_sum]

variable (h : Decay e B)

theorem parity_output (w : Balanced e) :
    parity e c t (output e c t B h w) = (-paritySign w.val) • output e c t B h w := by
  have hs := action_sum e c t B h (test e c t w)
  simp only [act_test,local_test] at hs
  have hm := hs.mapL (parity e c t).toContinuousLinearEquiv.toContinuousLinearMap
  change HasSum (fun g => parity e c t (hit e c t B g w)) _ at hm
  simp only [parity_hit] at hm
  exact hm.unique (hs.const_smul _)

theorem odd (x : (operator e c t B h).domain) :
    (parity e c t x.val,-parity e c t (operator e c t B h x)) ∈ (operator e c t B h).graph := by
  refine core_induction e c t (P := fun x =>
    (parity e c t x.val,-parity e c t (act e c t B h x)) ∈ (operator e c t B h).graph)
    x ?_ ?_ ?_ ?_
  · intro w
    change (parity e c t (prepared e c t w),-parity e c t (act e c t B h (test e c t w))) ∈ _
    rw [act_test,parity_output,neg_smul,neg_neg,parity_prepared]
    exact Submodule.smul_mem _ (paritySign w.val) (operator_test e c t B h w)
  · simp only [Submodule.coe_zero,map_zero,neg_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    simp only [Submodule.coe_add,map_add,neg_add]
    exact Submodule.add_mem _ hx hy
  · intro z x hx
    simp only [Submodule.coe_smul_of_tower,map_smul,← smul_neg]
    exact Submodule.smul_mem _ z hx

theorem formal (hh : Hermitian e B) :
    (operator e c t B h).IsFormalAdjoint (operator e c t B h) :=
  act_symmetric e c t B h hh

theorem closure_formal (hh : Hermitian e B) :
    (closedOp e c t B h).IsFormalAdjoint (closedOp e c t B h) :=
  closure_symmetric e c t B h hh

theorem closure_odd (hh : Hermitian e B) (x : (closedOp e c t B h).domain) :
    (parity e c t x.val,-parity e c t (closedOp e c t B h x)) ∈ (closedOp e c t B h).graph := by
  have hx := (closedOp e c t B h).mem_graph x
  rw [closure_graph e c t B h hh] at hx
  let T := fun z : ↥(fixed e) × ↥(fixed e) => (parity e c t z.1,-parity e c t z.2)
  have ht : Continuous T := by unfold T; fun_prop
  refine closure_minimal (s := ((operator e c t B h).graph : Set _))
    (t := T ⁻¹' ((closedOp e c t B h).graph : Set _)) ?_
    ((closure_closed e c t B h hh).preimage ht) hx
  rintro ⟨u,v⟩ huv
  obtain ⟨y,hy,hv⟩ := (operator e c t B h).mem_graph_iff.mp huv
  dsimp only at hy hv
  subst u v
  change (_,_) ∈ (closedOp e c t B h).graph
  rw [closure_graph e c t B h hh]
  exact Submodule.le_topologicalClosure _ (odd e c t B h y)

#print axioms parity_output
#print axioms odd
#print axioms formal
#print axioms closure_formal
#print axioms closure_odd
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus

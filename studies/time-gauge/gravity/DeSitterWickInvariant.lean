import DeSitterWickSeries

/-! # The closure acts on the common rapid domain and maps it into itself -/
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

theorem paths_one (x : fixed e) (w : Balanced e) (g : Ordered e) :
    HasSum (fun u : Signs × Bool => pathKet e c t B x (w,g,u))
      (coord e c t x w • hit e c t B g w) := by
  apply (hasSum_fintype (fun u : Signs × Bool => pathKet e c t B x (w,g,u))).summable.hasSum_iff.mpr
  rw [tsum_fintype,Fintype.sum_prod_type]
  simp only [pathKet,pathAmp,mul_smul,basis_entry,← Finset.smul_sum,← map_sum,hit]
  congr 2

theorem paths_row (h : Rapid e B) (x : fixed e) (hx : x ∈ fast e c t) (w : Balanced e) :
    HasSum (fun l : Channel e => pathKet e c t B x (w,l))
      (coord e c t x w • output e c t B h.decay w) := by
  have he := (paths_summable e c t B h x hx).prod_factor w
  have hs := (action_sum e c t B h.decay (test e c t w)).const_smul (coord e c t x w)
  simp only [act_test,local_test] at hs
  have ht := he.hasSum.prod_fiberwise (paths_one e c t B x w)
  exact he.hasSum_iff.mpr (ht.unique hs)

theorem output_sum (h : Rapid e B) (x : fixed e) (hx : x ∈ fast e c t) :
    HasSum (fun w => coord e c t x w • output e c t B h.decay w) (series e c t B x) :=
  (paths_summable e c t B h x hx).hasSum.prod_fiberwise (paths_row e c t B h x hx)

theorem series_graph (h : Rapid e B) (x : fixed e) (hx : x ∈ fast e c t) :
    (x,series e c t B x) ∈ graph e c t B h.decay := by
  have hs := (expansion e c t x).prodMk (output_sum e c t B h x hx)
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hs ?_
  refine Eventually.of_forall (fun s => Submodule.sum_mem _ (fun w _ => ?_))
  exact Submodule.smul_mem _ (coord e c t x w) (graph_test e c t B h.decay w)

theorem invariant (h : Rapid e B) (hh : Hermitian e B) (x : fixed e) (hx : x ∈ fast e c t) :
    (x,series e c t B x) ∈ (closedOp e c t B h.decay).graph ∧
    series e c t B x ∈ fast e c t := by
  rw [closure_graph e c t B h.decay hh]
  exact ⟨series_graph e c t B h x hx,series_fast e c t B h x hx⟩

#print axioms paths_row
#print axioms series_graph
#print axioms invariant
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus

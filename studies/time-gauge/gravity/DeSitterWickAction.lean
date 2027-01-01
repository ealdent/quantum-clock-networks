import DeSitterWickInvariant
import DeSitterWickSmear

/-! # Iteration and reference-time covariance on one common domain -/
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


variable (e : Catalog) (c t : ℝ) (B : Coeffs e) (h : Rapid e B)

def action : Module.End ℂ (↥(fast e c t)) where
  toFun x := ⟨series e c t B x.val,series_fast e c t B h x.val x.property⟩
  map_add' x y := by
    apply Subtype.ext
    have hx := output_sum e c t B h x.val x.property
    have hy := output_sum e c t B h y.val y.property
    have hxy := output_sum e c t B h (x+y).val (x+y).property
    simp only [coord,Submodule.coe_add,inner_add_right,add_smul] at hxy
    exact hxy.unique (hx.add hy)
  map_smul' z x := by
    apply Subtype.ext
    have hx := output_sum e c t B h x.val x.property
    have hzx := output_sum e c t B h (z • x).val (z • x).property
    simp only [coord,Submodule.coe_smul_of_tower,inner_smul_right,mul_smul] at hzx
    exact hzx.unique (hx.const_smul z)

theorem action_graph (hh : Hermitian e B) (x : fast e c t) :
    (x.val,(action e c t B h x).val) ∈ (closedOp e c t B h.decay).graph :=
  (invariant e c t B h hh x.val x.property).1

theorem action_symmetric (hh : Hermitian e B) (x y : fast e c t) :
    ⟪action e c t B h x,y⟫_ℂ = ⟪x,action e c t B h y⟫_ℂ :=
  graph_symmetric e c t B h.decay hh
    (series_graph e c t B h x.val x.property)
    (series_graph e c t B h y.val y.property)

theorem powers_graph (hh : Hermitian e B) (x : fast e c t) (n : ℕ) :
    (((action e c t B h ^ n) x).val,((action e c t B h ^ (n+1)) x).val) ∈
      (closedOp e c t B h.decay).graph := by
  rw [pow_succ',Module.End.mul_apply]
  exact action_graph e c t B h hh _

theorem action_core (hh : Hermitian e B) (x : core e c t) :
    (action e c t B h ⟨x.val,core_fast e c t x.property⟩).val = act e c t B h.decay x := by
  apply sub_eq_zero.mp
  have h₁ := series_graph e c t B h x.val (core_fast e c t x.property)
  have h₂ : (x.val,act e c t B h.decay x) ∈ graph e c t B h.decay :=
    Submodule.le_topologicalClosure _ ((operator e c t B h.decay).mem_graph x)
  exact graph_zero e c t B h.decay hh _ (Submodule.sub_mem _ h₁ h₂) (sub_self _)

theorem fast_evolution (r : ℝ) (x : fixed e) :
    evolution e c t r x ∈ fast e c r ↔ x ∈ fast e c t := by
  have he (w : Balanced e) : ⟪prepared e c r w,evolution e c t r x⟫_ℂ = ⟪prepared e c t w,x⟫_ℂ := by
    rw [prepared,← evolved e c t r,LinearIsometryEquiv.inner_map_map,prepared]
  simp only [fast_iff,he]

include h in
theorem series_evolution (r : ℝ) (x : fixed e) (hx : x ∈ fast e c t) :
    series e c r B (evolution e c t r x) = evolution e c t r (series e c t B x) := by
  have hh := (fast_evolution e c t r x).mpr hx
  have ht := (output_sum e c t B h x hx).mapL
    (evolution e c t r).toContinuousLinearEquiv.toContinuousLinearMap
  refine (output_sum e c r B h _ hh).unique ?_
  convert ht using 1
  funext w
  change _ = evolution e c t r (coord e c t x w • output e c t B h.decay w)
  rw [coord,prepared,← evolved e c t r,LinearIsometryEquiv.inner_map_map,map_smul,
    output,output,evolved]
  rfl

#print axioms action_graph
#print axioms action_symmetric
#print axioms powers_graph
#print axioms action_core
#print axioms fast_evolution
#print axioms series_evolution
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus

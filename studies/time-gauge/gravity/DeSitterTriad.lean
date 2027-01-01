import DeSitterTriadAction

/-! # Momentum-conserving three-tensor readings on the translation-fixed clock

See DeSitterTriad.md. The cubic coupling itself is external to this calculation. -/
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

namespace Triad

theorem source_result (g : Triad) (e : Catalog) (c t : ℝ) :
    g.vertex e c t ∈ fixed e ∧
    ‖g.excited e c t‖ = 1 ∧
    ‖⟪g.excited e c t,g.source e c t⟫_ℂ‖ =
      √2 * (sd c (siteK g.a) t * sd c (siteK g.b) t * sd c (siteK g.d) t) ∧
    g.source e c t ≠ 0 := by
  have h : 0 < √2 * (sd c (siteK g.a) t * sd c (siteK g.b) t * sd c (siteK g.d) t) :=
    mul_pos (by norm_num) (mul_pos (mul_pos (sd_pos _ _ (siteK_pos _))
      (sd_pos _ _ (siteK_pos _))) (sd_pos _ _ (siteK_pos _)))
  refine ⟨g.vertex_mem e c t,g.unit e c t,g.vertex_norm e c t,?_⟩
  intro he
  have hz := g.source_overlap e c t
  rw [he,inner_zero_right] at hz
  rw [← amplitude₃_norm,← hz,norm_zero] at h
  exact lt_irrefl _ h

#print axioms source_result
#print axioms realized
#print axioms bessel
#print axioms coefficient_norm
#print axioms vertex_eq
#print axioms position_symmetric
end Triad

end ADM.Quantum.HJ.Flow.DeSitter.Torus

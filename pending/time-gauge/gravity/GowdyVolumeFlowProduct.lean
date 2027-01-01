import GowdyVolumeFlow

/-! # Differentiate a strongly continuous moving unitary on a varying input -/
noncomputable section
namespace ADM.Gowdy.VolumeFlow
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealWindow Set
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped ComplexConjugate
variable {c t : ℝ} {f : ℝ → Kin E} {u v x z : Kin E} {P C : E →L[ℂ] E}

variable [CompleteSpace E]
open VolumeProp
variable (A : Model E)

theorem varying_unitary {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {g : ℝ → X} {a : ℝ} {v w : X} (B : ℝ → Op X)
    (hc : Continuous (fun r : ℝ × X => B r.1 r.2))
    (hg : HasDerivAt g v a) (hb : HasDerivAt (fun t => B t (g a)) w a) :
    HasDerivAt (fun t => B t (g t)) (B a v + w) a := by
  rw [hasDerivAt_iff_tendsto_slope] at hg hb ⊢
  have ht : Tendsto (fun t => (t,slope g a t)) (𝓝[≠] a) (𝓝 (a,v)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hg
  refine (((hc.tendsto _).comp ht).add hb).congr' (Eventually.of_forall fun t => ?_)
  change B t (slope g a t) + slope (fun t => B t (g a)) a t = _
  simp only [slope_def_module, map_sub, ← Complex.coe_smul (t-a)⁻¹, map_smul, ← smul_add,sub_add_sub_cancel]

#print axioms varying_unitary

end ADM.Gowdy.VolumeFlow

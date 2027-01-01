import TorusDefectRotation

/-! # The coherent transform under arbitrary phase shifts -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift Charge.occupationLaw Charge.omitted Charge.outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite MeasureTheory
variable (w : AllMode → ℝ) (θ : ℝ)

def pull : Lp ℂ 2 (law AllMode) →ₗᵢ[ℂ] Lp ℂ 2 (law AllMode) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (law_turn w θ)

theorem pull_ae (g : Lp ℂ 2 (law AllMode)) :
    ⇑(pull w θ g) =ᵐ[law AllMode] g ∘ turn w θ :=
  Lp.coeFn_compMeasurePreserving g (law_turn w θ)

theorem pull_mode (μ : AllOcc) :
    pull w θ (mode μ) = phase w θ μ • mode μ := by
  apply Lp.ext
  filter_upwards [pull_ae w θ (mode μ),mode_ae μ,
    (law_turn w θ).quasiMeasurePreserving.ae (mode_ae μ),
    Lp.coeFn_smul (phase w θ μ) (mode μ)] with y hs hc hr hm
  change mode μ (turn w θ y) = _ at hr
  rw [hs,Function.comp_apply,hr,coeff_turn,map_mul,hm,Pi.smul_apply,hc]
  rfl

theorem analyzed (x : ↥neutral) :
    pull w θ (analyze AllMode x.val) = analyze AllMode (rotation w θ x).val := by
  refine ((pull w θ).toContinuousLinearMap.hasSum (analyze_sum x.val)).unique ?_
  refine (analyze_sum (rotation w θ x).val).congr_fun fun μ => ?_
  change pull w θ (x.val μ • mode μ) = (rotation w θ x).val μ • mode μ
  rw [entry,map_smul,pull_mode,smul_smul,mul_comm]

theorem rotation_ae (x : ↥neutral) :
    ⇑(analyze AllMode (rotation w θ x).val) =ᵐ[law AllMode] (analyze AllMode x.val) ∘ turn w θ := by
  rw [← analyzed]
  exact pull_ae _ _ _


#print axioms pull_mode
#print axioms analyzed
#print axioms rotation_ae

end ADM.Quantum.TorusAtlas.Clip.Defect

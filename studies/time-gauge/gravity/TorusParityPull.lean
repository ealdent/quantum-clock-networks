import TorusParityMap

/-! # The one-site parity is the sign flip of the corresponding Husimi labels -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open MeasureTheory AntiWick.Infinite
open AntiWick (turn character)
open scoped ENNReal

def pull (k : Site) : Lp ℂ 2 (law AllMode) →ₗᵢ[ℂ] Lp ℂ 2 (law AllMode) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (law_turn (mark k) Real.pi)

theorem pull_ae (k : Site) (g : Lp ℂ 2 (law AllMode)) :
    ⇑(pull k g) =ᵐ[law AllMode] g ∘ flip k :=
  Lp.coeFn_compMeasurePreserving g (law_turn (mark k) Real.pi)

theorem pull_mode (k : Site) (μ : AllOcc) :
    pull k (mode μ) = sign k μ • mode μ := by
  apply Lp.ext
  filter_upwards [pull_ae k (mode μ),mode_ae μ,
    (law_turn (mark k) Real.pi).quasiMeasurePreserving.ae (mode_ae μ),
    Lp.coeFn_smul (sign k μ) (mode μ)] with y hs hc hr hm
  change mode μ (turn (mark k) Real.pi y) = _ at hr
  have he : conj (sign k μ) = sign k μ := by simp [sign]
  rw [hs,Function.comp_apply,flip,hr,coeff_turn,sign_eq,map_mul,he,hm,Pi.smul_apply,hc]
  rfl

theorem analyzed (k : Site) (x : ↥neutral) :
    pull k (analyze AllMode x.val) = analyze AllMode (parity k x).val := by
  refine ((pull k).toContinuousLinearMap.hasSum (analyze_sum x.val)).unique ?_
  refine (analyze_sum (parity k x).val).congr_fun fun μ => ?_
  change pull k (x.val μ • mode μ) = (parity k x).val μ • mode μ
  rw [entry,map_smul,pull_mode,smul_smul,mul_comm]

theorem flip_ae (k : Site) (x : ↥neutral) :
    ⇑(analyze AllMode (parity k x).val) =ᵐ[law AllMode] (analyze AllMode x.val) ∘ flip k := by
  rw [← analyzed]
  exact pull_ae _ _

#print axioms pull_mode
#print axioms analyzed
#print axioms flip_ae

end ADM.Quantum.TorusAtlas.Clip.WaveParity

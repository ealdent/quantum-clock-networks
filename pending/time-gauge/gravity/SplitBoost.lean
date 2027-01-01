import SplitBoostGenerator
import SplitBoostMetric
import ShapeSmooth

/-! # Uniform spatial derivatives and Gaussian convergence for the lapse generator -/
noncomputable section
namespace ADM.Split.Finite.GNS.Boost
open Real TorusSpace VolumeLaw Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3000

open Moment (variance)

/-- The ADM shift from the two flat normal lapses generates the action in every spatial jet. -/
theorem lapse_jets (f : R) :
    JetVariation (fun t => (coords t).lapse f) (SplitADM.lapseRate X f) :=
  Quantum.ShapeTime.smooth_jets (lapse_joint f) (lapse_rate f)

private theorem secant_joint (f : R) :
    Continuous (fun p : ℝ × Point => eval p.2 (secant (fun t => (coords t).lapse f)
      (SplitADM.lapseRate X f) p.1)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  by_cases ht : t = 0
  · subst t
    exact (lapse_jets f).base x
  have h : Continuous (fun p : ℝ × Point => eval p.2 ((coords 0).lapse f)) :=
    (smooth _).continuous.comp continuous_snd
  have hc := ((lapse_joint f).continuous.sub h).continuousAt (x := (t,x))
  refine (hc.div continuousAt_fst ht).congr ?_
  filter_upwards [continuousAt_fst.tendsto.eventually_ne ht] with p hp
  exact (secant_eval (fun s => (coords s).lapse f) (SplitADM.lapseRate X f) p.2 hp).symm

/-- The difference quotient converges in the Gaussian seminorm with any fixed weight. -/
theorem variance_rate (p f : R) :
    Tendsto (fun t : ℝ => variance
      (p * (t⁻¹ • ((coords t).lapse f - f) - SplitADM.lapseRate X f)))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  let g (t : ℝ) := p * (secant (fun s => (coords s).lapse f) (SplitADM.lapseRate X f) t -
    SplitADM.lapseRate X f)
  have h : Continuous (fun t => variance (g t)) := by
    apply variance_joint
    simp only [g,map_mul,map_sub]
    exact ((smooth p).continuous.comp continuous_snd).mul
      ((secant_joint f).sub ((smooth _).continuous.comp continuous_snd))
  have e : variance (g 0) = 0 := by simp [g,variance]
  have k := h.tendsto 0
  rw [e] at k
  refine (k.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [g]
  rw [secant,if_neg (show t ≠ 0 from ht),lapse_zero]

#print axioms lapse_jets
#print axioms variance_rate

end ADM.Split.Finite.GNS.Boost

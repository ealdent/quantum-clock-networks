import WickScaleTrigger
import ConeReadTrials

/-!
Finite-shot guarantee after exact rate triggering. Only factorization of
each pair of trials and the stated single-trial Born probability are used.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Flow Flow.DeSitter Flow.DeSitter.Torus
open Filter Set Wick
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
variable {c d s t u v : ℝ} {f p : ℝ → ℂ}
open MeasureTheory (Measure IsProbabilityMeasure measureReal_mono)
open ADM.Cone.Volume.Read.Trials

namespace Protocol
variable {g : Triad} (P : Protocol g) (e : Catalog)

theorem trigger_failed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd : d ≠ 0) {M : ℝ} (hc : c ≠ 0) (hM : |hubble c| ≤ M)
    (h : History s t (P.applied e c)) (ht : DeSitter.rate c t = DeSitter.rate d 1)
    {N : ℕ} (hN : 0 < N) {E : Fin N → Set Ω}
    (hE : Bernoulli μ E (P.triggerProb e d M hc h)) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    μ.real {outcome | ((1/2:ℝ)^n * P.cutoff e + 2 * (ε / ‖P.slopeAt (DeSitter.rate d 1)‖)) /
      P.coupling e M < |P.estimateH e M (referenceRecord e d (average E outcome)) n - hubble c|} ≤
      1 / (4 * (N:ℝ) * ε^2) := by
  apply le_trans _ (hE.error_bound hN he)
  refine measureReal_mono ?_
  intro outcome houtcome
  change ε < |P.triggerProb e d M hc h - average E outcome|
  by_contra! hu
  rw [abs_sub_comm] at hu
  simp only [Set.mem_setOf_eq] at houtcome
  refine (not_lt.mpr ?_) houtcome
  apply (P.trigger_accuracy e hd hc hM h ht (average E outcome) n).trans
  apply div_le_div_of_nonneg_right _ (P.coupling_pos e M).le
  gcongr

/-- Uniform in both signs and all nonzero rates below the chosen bound.
N is the shot count and n is the number of scalar postprocessing steps.
The branch and endpoint are set by an exact rate trigger. -/
theorem finite_precision (M : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ n N : ℕ, 0 < N ∧ ∀ {c d s t : ℝ}, d ≠ 0 → ∀ (hc : c ≠ 0), |hubble c| ≤ M →
      ∀ h : History s t (P.applied e c), DeSitter.rate c t = DeSitter.rate d 1 →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (E : Fin N → Set Ω), Bernoulli μ E (P.triggerProb e d M hc h) →
        μ.real {outcome | δ < |P.estimateH e M (referenceRecord e d (average E outcome)) n - hubble c|} ≤ η := by
  let Z := min ‖P.referenceSlope (-4)‖ ‖P.referenceSlope 4‖
  have hZ : 0 < Z := lt_min (norm_pos_iff.mpr (P.detects _ (by norm_num)))
    (norm_pos_iff.mpr (P.detects _ (by norm_num)))
  let α := P.coupling e M
  have hα : 0 < α := P.coupling_pos e M
  let ε := δ * α * Z / 4
  have he : 0 < ε := by unfold ε; positivity
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).mul_const (P.cutoff e)
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds
    (show 0 < δ * α / 2 by positivity))).exists
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (4 * η * ε^2))
  have h0 : (0:ℝ) < N := lt_trans (by positivity) hN
  have hN' : 0 < N := by exact_mod_cast h0
  refine ⟨n,N,hN',?_⟩
  intro c d s t hd hc hM h htime Ω m μ inst E hE
  have hz : Z ≤ ‖P.slopeAt (DeSitter.rate d 1)‖ := by
    unfold slopeAt standard
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hb : ((1/2:ℝ)^n * P.cutoff e + 2 * (ε / ‖P.slopeAt (DeSitter.rate d 1)‖)) /
      P.coupling e M ≤ δ := by
    rw [div_le_iff₀ hα]
    have hu := div_le_div_of_nonneg_left he.le hZ hz
    have heq : ε / Z = δ * α / 4 := by unfold ε; field_simp
    rw [heq] at hu
    change (1/2:ℝ)^n * P.cutoff e < δ * α / 2 at hn
    linarith
  have hs := P.trigger_failed e hd hc hM h htime hN' hE n he
  refine (measureReal_mono (μ := μ) (fun outcome houtcome => lt_of_le_of_lt hb houtcome)).trans (hs.trans ?_)
  rw [div_le_iff₀ (by positivity : 0 < 4 * (N:ℝ) * ε^2)]
  rw [div_lt_iff₀ (by positivity : 0 < 4 * η * ε^2)] at hN
  linarith

end Protocol
#print axioms Protocol.trigger_failed
#print axioms Protocol.finite_precision
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale

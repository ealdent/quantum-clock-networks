import WickScaleTrials
import ConeReadProduct

/-! Product Born sampling and a uniform finite-shot theorem for one triangle. -/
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
open MeasureTheory (Measure IsProbabilityMeasure measureReal_def)
open ADM.Cone.Volume.Read.Trials

/-- The indicator law, represented on the two points 0 and 1. -/
def binaryLaw (b : ℝ) : Measure ℝ :=
  ENNReal.ofReal b • Measure.dirac 1 + ENNReal.ofReal (1-b) • Measure.dirac 0

def shots (N : ℕ) (b : ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N => binaryLaw b

def yes (N : ℕ) (i : Fin N) : Set (Fin N → ℝ) := {x | 0 < x i}

theorem shot_law {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (N : ℕ) :
    IsProbabilityMeasure (shots N b) ∧ Bernoulli (shots N b) (yes N) b := by
  haveI : IsProbabilityMeasure (binaryLaw b) := by
    constructor
    simp only [binaryLaw, Measure.add_apply, Measure.smul_apply, MeasureTheory.measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hb.1 (sub_nonneg.mpr hb.2), add_sub_cancel, ENNReal.ofReal_one]
  have ht : (binaryLaw b).real (Ioi 0) = b := by
    rw [measureReal_def]
    simp [binaryLaw, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply',
      measurableSet_Ioi, ENNReal.toReal_ofReal hb.1]
  refine ⟨by unfold shots; infer_instance, ⟨?_,?_,?_⟩⟩
  · intro i
    exact measurableSet_lt measurable_const (measurable_pi_apply i)
  · intro i
    have h := ADM.Cone.Volume.Read.joint_probability (ν:=binaryLaw b) ({i} : Finset (Fin N)) 0
    simpa [shots,yes,ht] using h
  · intro i j hij
    have h := ADM.Cone.Volume.Read.joint_probability (ν:=binaryLaw b) ({i,j} : Finset (Fin N)) 0
    rw [show {x : Fin N → ℝ | ∀ l ∈ ({i,j} : Finset (Fin N)), (0:ℝ) < x l} =
      yes N i ∩ yes N j by ext x; simp [yes]] at h
    simpa [shots,ht,hij] using h

namespace Protocol
variable {g : Triad} (P : Protocol g) (e : Catalog)

theorem triggerProb_mem (d M : ℝ) (hc : c ≠ 0) (h : History s t (P.applied e c)) :
    P.triggerProb e d M hc h ∈ Icc (0:ℝ) 1 := by
  have he := P.trigger_effect e d ((P.physical e hc h).preparation e t (P.coupling e M))
  rw [((P.physical e hc h).trials e).unit, one_pow] at he
  exact he

/-- Uniform shot count N and scalar iteration count n chosen before c.
The start and end are the two rate triggers on the selected sign branch. -/
theorem triggered_shots (M : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ n N : ℕ, 0 < N ∧ ∀ c : ℝ, ∀ hc : c ≠ 0, |hubble c| ≤ M →
      let d := standard (hubble c)
      ∃ s t, ∃ h : History s t (P.applied e c),
        let b := P.triggerProb e d M hc h
        freeRate e (freePair e (Torus.state e c s)) = DeSitter.rate d (-1) ∧
        freeRate e (freePair e (Torus.state e c t)) = DeSitter.rate d 1 ∧
        IsProbabilityMeasure (shots N b) ∧
        (shots N b).real {x | δ < |P.estimateH e M (referenceRecord e d (average (yes N) x)) n -
          hubble c|} ≤ η := by
  obtain ⟨n,N,hN,hs⟩ := P.finite_precision e M hδ hη
  refine ⟨n,N,hN,?_⟩
  intro c hc hM
  let d := standard (hubble c)
  obtain ⟨s,t,h,hi,hf⟩ := P.triggered_run e hc
  obtain ⟨hm,hb⟩ := shot_law (P.triggerProb_mem e d M hc h) N
  haveI := hm
  rw [freeRate_eq] at hf
  exact ⟨s,t,h,hi,(freeRate_eq _ _ _).trans hf,hm,
    hs (standard_ne _) hc hM h hf _ _ hb⟩

end Protocol
#print axioms shot_law
#print axioms Protocol.triggered_shots
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale

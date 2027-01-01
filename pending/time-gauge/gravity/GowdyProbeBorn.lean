import GowdyProbeVariance

/-! # The two fixed preparations and their actual projective laws -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

open ProbabilityTheory Calibration
open scoped ENNReal

/-- The signal arm uses a single translation-invariant two-quantum pair at
frequency i+1. The reference arm always uses the same physical vacuum. -/
def prepare (i : ℕ) (b : Bool) : fixed := if b then physicalPair i else Physical.vacuum

theorem normalized (i : ℕ) (b : Bool) : ‖prepare i b‖ = 1 := by
  cases b
  · exact vacuum_unit
  · exact physicalPair_orthonormal.1 i

theorem domain (A : Prescription) (i : ℕ) (b : Bool) : prepare i b ∈ A.metricMean.domain := by
  cases b
  · exact A.vacuum_mem
  · exact common_domain A i

def target (s a t : ℝ) (i : ℕ) := (integrated (freq i) s a t).mean
def coupling (s a t : ℝ) (i : ℕ) := ‖(integrated (freq i) s a t).pair‖^2

def level (s a t : ℝ) (i : ℕ) (b : Bool) :=
  (2 * meanChange s a t + if b then 4 * target s a t i else 0) / Back.period

def noise (s a t : ℝ) (i : ℕ) (b : Bool) :=
  (4 * pairPower s a t + if b then 16 * coupling s a t i else 0) / Back.period^2

variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

def law (i : ℕ) (b : Bool) := measurement hs ha ht (prepare i b)

instance probability (i : ℕ) (b : Bool) : IsProbabilityMeasure (law hs ha ht i b) :=
  measurement_probability hs ha ht (normalized i b)

theorem born (i : ℕ) (b : Bool) {U : Set ℝ} (hU : MeasurableSet U) :
    law hs ha ht i b U = ENNReal.ofReal (‖projector hs ha ht U (prepare i b)‖^2) :=
  measurement_born hs ha ht (prepare i b) hU

theorem second (i : ℕ) (b : Bool) : MemLp (fun r : ℝ => r) 2 (law hs ha ht i b) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    ((measurement_domain hs ha ht _).mp (domain _ _ _))

theorem moments (i : ℕ) (b : Bool) :
    (∫ r, r ∂law hs ha ht i b) = level s a t i b ∧
    Var[fun r => r; law hs ha ht i b] = noise s a t i b := by
  rw [variance_eq_integral (by fun_prop)]
  cases b with
  | false =>
    obtain ⟨_,_,hm,_,hv⟩ := vacuum_statistics hs ha ht
    simp only [law,prepare,level,noise,Bool.false_eq_true,if_false,add_zero,hm,hv,and_self]
  | true =>
    let A := accumulated hs ha ht
    have h := measurement_moments hs ha ht (probe_graph A i)
    have e : (level s a t i true:ℂ) = ⟪physicalPair i,output A i⟫_ℂ := by
      rw [output_mean,period_eq,show A.onVacuum = changeVector s a t from
        accumulated_onVacuum hs ha ht,change_mean]
      simp only [A,accumulated,level,if_true,target]
      push_cast
      ring
    have hm : (∫ r, r ∂law hs ha ht i true) = level s a t i true :=
      h.2.1.trans (congrArg Complex.re e.symm)
    refine ⟨hm,?_⟩
    rw [hm]
    refine (h.2.2 _).2.trans ?_
    rw [e,output_variance,show A.onVacuum = changeVector s a t from
      accumulated_onVacuum hs ha ht,change_variance hs ha ht]
    rfl

include hs ha ht

theorem fits : Fits (target s a t) a t := by
  refine (integrated_mean_summable hs ha ht).of_abs.congr fun i => ?_
  rw [integratedCounter_eq (freq_pos i) ha ht]
  rfl

theorem identifies {r b u : ℝ} (hr : 0 < r) (hb : 0 < b) (hu : 0 < u)
    (hne : t ≠ a) (h : ∀ i, target s a t i = target r b u i) : a = b ∧ t = u := by
  have f := fits hs ha ht
  have g := fits hr hb hu
  rw [←funext h] at g
  exact f.identifies ha ht hb hu hne g

#print axioms domain
#print axioms born
#print axioms moments
#print axioms fits
#print axioms identifies
end ADM.Gowdy.Operator.Probe

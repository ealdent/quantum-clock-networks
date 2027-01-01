import GowdyProbeDesign

/-!
# Finite probes of accumulated polarized Gowdy geometry

The full operator and its projective laws are those of GowdySpectrum.
The preparation, mode choices and readout do not consult the unknown
endpoints. See GowdyProbe.md for both protocols and assumptions.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048
open ProbabilityTheory Calibration
open scoped ENNReal


variable {s a t : ℝ}

/-- At coincident endpoints the projective law collapses at zero on
every unit vector, even if one changes the reference area. -/
theorem coincident (hs : 0 < s) (ha : 0 < a) {x : fixed} (hx : ‖x‖ = 1) :
    measurement hs ha ha x = Measure.dirac 0 := by
  have hz := (measurement_sharp hs ha ha 0 x).mp ((equal_graph hs ha x _).mpr (by simp))
  ext S hS
  rw [measurement_born hs ha ha x hS,Measure.dirac_apply' _ hS]
  have he := (spectral_family hs ha ha).2.1 S {0} x
  rw [hz] at he
  by_cases h : (0:ℝ) ∈ S
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h),hz] at he
    rw [he,hx,Set.indicator_of_mem h]
    simp
  · rw [Set.inter_singleton_eq_empty.mpr h,(spectral_family hs ha ha).1 x |>.1] at he
    rw [he,Set.indicator_of_notMem h]
    simp

/-- With the cubic schedule, almost every infinite transcript has
consistent finite-prefix estimates, simultaneously for all common offsets. -/
theorem recovering (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hne : t ≠ a) :
    ∀ᵐ x ∂experiment hs ha ht, ∀ d : ℕ → ℕ → ℝ,
      Tendsto (fun n => endpoints cubic n (shifted d x)) atTop (𝓝 (a,t)) :=
  (fresh hs ha ht).consistent cubic_schedule hne

namespace TwoMode

/-- Every pair of distinct admissible endpoint hypotheses can be
distinguished by a finite, offset-invariant decision event with both
error probabilities as small as prescribed. -/
theorem distinguish {r M g r' M' g' s' a' t' δ : ℝ}
    (w : Window r M g s a t) (w' : Window r' M' g' s' a' t')
    (hne : (a,t) ≠ (a',t')) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∃ S : Set (Record i), MeasurableSet S ∧
      (∀ x d, register d x ∈ S ↔ x ∈ S) ∧
      1-δ ≤ (distribution w.hs w.ha w.ht i).real S ∧
      (distribution w'.hs w'.ha w'.ht i).real S ≤ δ := by
  let ε := dist (a,t) (a',t') / 3
  have hp := dist_pos.mpr hne
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [enough (r := r) (δ := δ) w.hi w.separation he,
    enough (r := r') (δ := δ) w'.hi w'.separation he] with i hi hj
  let S := {x : Record i | dist (report i x) (a,t) ≤ ε}
  have hS : MeasurableSet S :=
    measurableSet_le ((measurable_report i).dist measurable_const) measurable_const
  have h := certified hd hi w (fun _ _ => 0)
  have h' := certified hd hj w' (fun _ _ => 0)
  simp only [invariant] at h h'
  refine ⟨S,hS,fun x d => by simp only [S,Set.mem_setOf_eq,invariant],?_,?_⟩
  · have hc : (distribution w.hs w.ha w.ht i).real Sᶜ ≤ δ := by
      simpa only [S,Set.compl_setOf,not_le] using h
    rw [measureReal_compl hS,measureReal_univ_eq_one] at hc
    linarith
  · refine (measureReal_mono ?_).trans h'
    intro x hx
    change dist (report i x) (a,t) ≤ ε at hx
    change ε < dist (report i x) (a',t')
    have hm := dist_triangle (a,t) (report i x) (a',t')
    rw [dist_comm (a,t) (report i x)] at hm
    unfold ε at *
    linarith

end TwoMode

#print axioms coincident
#print axioms recovering
#print axioms batch_accuracy
#print axioms TwoMode.uniform_accuracy
#print axioms TwoMode.distinguish
end ADM.Gowdy.Operator.Probe

import GowdySpectrumSelector

/-!
# Self-adjoint accumulated metric change and joint spectral calibration

The original renormalized mean change on the paired, translation-fixed
Gowdy tower is self-adjoint. Its spectral measure recovers the actual
operator moments. The extreme levels in five charge sectors per
frequency determine the two positive area endpoints whenever distinct.

See GowdySpectrum.md for conventions, proof structure and limitations.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

open scoped ENNReal
open Occupation

variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

/-- Closure on the original coherent domain, explicit domain, complete
physical spectrum and a bounded compact inverse away from it. -/
theorem geometric_observable :
    let G := (accumulated hs ha ht).metricMean
    (gammaCore s a t).graph.topologicalClosure = G.graph ∧ IsSelfAdjoint G ∧
    Diagonal G (basis hs ha ht) (reading hs ha ht) ∧
    (∀ x : fixed, x ∈ G.domain ↔ Integrable (fun r : ℝ => r^2) (measurement hs ha ht x)) ∧
    (∀ z : ℂ, ¬ InResolvent G z ↔ ∃ w : Balanced, (reading hs ha ht w:ℂ) = z) ∧
    (t ≠ a → ∀ z : ℂ, InResolvent G z →
      ∃ R : (↥fixed) →L[ℂ] (↥fixed), IsCompactOperator R ∧
        ∀ x y : fixed, (x,y) ∈ G.graph ↔ R (y-z • x) = x) := by
  refine ⟨gamma_closure hs ha ht,accumulated_selfAdjoint hs ha ht,decomposition hs ha ht,
    measurement_domain hs ha ht,fun z => (pure_point hs ha ht z).trans (spectral_values hs ha ht z),
    fun hne z hR => ?_⟩
  exact ((decomposition hs ha ht).compact_alternative (reading_finite hs ha ht hne) z).mpr
    hR.not_eigen

namespace Charges

theorem observed_mem (hne : t ≠ a) (i j : ℕ) (hij : i ≠ j) :
    observed (accumulated hs ha ht).metricMean i j ∈
      sector (accumulated hs ha ht).metricMean i j := by
  rcases lt_or_gt_of_ne hne with h|h
  · have he := minimum (strict hs ht ha h) hij
    have e : IsGreatest (sector (accumulated hs ha ht).metricMean i j)
        (-lineValue (accumulated hs ht ha) i j) := by
      refine ⟨(reverse_sector hs ht ha _ _ _).mpr (by rw [neg_neg]; exact he.1),fun r er => ?_⟩
      exact le_neg.mpr (he.2 ((reverse_sector hs ht ha i j r).mp er))
    rw [observed,endpoint,if_neg (reverse_unbounded hs ht ha h),e.csSup_eq]
    exact e.1
  · have he := minimum (strict hs ha ht h) hij
    rw [observed,endpoint,if_pos (bounded_forward hs ha ht h),he.csInf_eq]
    exact he.1

/-- A sharp joint outcome really occurs in a unit vector of the
physical space. This is an existence result about this spectral event. -/
theorem attained (hne : t ≠ a) (i j : ℕ) (hij : i ≠ j) :
    let r := observed (accumulated hs ha ht).metricMean i j
    ∃ x : fixed, ‖x‖ = 1 ∧ selector i j x = x ∧
      projector hs ha ht {r} x = x ∧ measurement hs ha ht x {r} = 1 := by
  let r := observed (accumulated hs ha ht).metricMean i j
  obtain ⟨v,hv,he,hs'⟩ := observed_mem hs ha ht hne i j hij
  let c := (‖v‖:ℂ)⁻¹
  have hn : ‖c • v‖ = 1 := by
    rw [norm_smul,show c = (‖v‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hp : projector hs ha ht {r} (c • v) = c • v := by
    rw [map_smul,(measurement_sharp hs ha ht r v).mp he]
  refine ⟨c • v,hn,?_,hp,?_⟩
  · rw [map_smul,(selector_iff _ _ _).mpr hs']
  · rw [measurement_born _ _ _ _ (measurableSet_singleton r),hp,hn]
    simp

end Charges
open Charges

/-- The data are joint spectral edges, with the error model specified
by Accurate. The estimator itself takes only those real numbers. -/
theorem geometric_clock (hne : t ≠ a) :
    let T := (accumulated hs ha ht).metricMean
    (∀ i j : ℕ, i ≠ j →
      ∃ x : fixed, ‖x‖ = 1 ∧ selector i j x = x ∧
        projector hs ha ht {observed T i j} x = x ∧
        measurement hs ha ht x {observed T i j} = 1) ∧
    Tendsto (inferAreas (observed T)) atTop (𝓝 (a,t)) ∧
    (∀ g : Readings, Accurate T g → Tendsto (inferAreas g) atTop (𝓝 (a,t))) ∧
    (∀ g h : Readings, ∀ n : ℕ, 0 < n → (∀ j k, j < k → k < 12*n → g j k = h j k) →
      inferAreas g n = inferAreas h n) :=
  ⟨attained hs ha ht hne,ideal hs ha ht hne,fun _ => recovers hs ha ht hne,finite_access⟩

#print axioms accumulated_selfAdjoint
#print axioms gamma_unique
#print axioms geometric_observable
#print axioms spectral_floor
#print axioms exact_gap
#print axioms spectral_family
#print axioms vacuum_statistics
#print axioms Rebase.spectral_set
#print axioms Charges.commutes
#print axioms Charges.attained
#print axioms geometric_clock
end ADM.Gowdy.Operator.Spectrum

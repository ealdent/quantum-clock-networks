import DeSitterPhysicalEquivalence
import DeSitterPhysicalExcited
import DeSitterPhysicalRisk

/-! # The translation-invariant tensor clock

This combines exact grouping, the fixed Hilbert space, the evolution,
and the operational clock statements. See DeSitterPhysical.md for scope. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

open Binary

/-- With the background calibrated, two equally specified binary effects separate
the family of times and no single-copy decision rule can discriminate perfectly. -/
theorem clock (e : Catalog) {c : ℝ} (hc : c ≠ 0) (s t : ℝ) (i : ℕ) :
    ((prob (probe e i 1 1) (state e c t) = prob (probe e i 1 1) (state e c s) ∧
      prob (probe e i 1 (-1)) (state e c t) = prob (probe e i 1 (-1)) (state e c s)) ↔ t = s) ∧
    (∀ A : Observable e, Effect A → 0 < risk A (state e c s) (state e c t)) := by
  constructor
  · rw [two_tests]
    constructor
    · intro h
      by_contra he
      exact no_return e c s t hc (Ne.symm he) ((phase_iff e c s c t).mpr h)
    · rintro rfl
      rfl
  · exact fun A h => (optimum_positive e c s c t).trans_le ((sharp e c s c t).1 A h)

#print axioms clock
#print axioms restricted_model
#print axioms basis_apply
#print axioms detector_invariant
#print axioms phase_iff
#print axioms sharp_invariant

end ADM.Quantum.HJ.Flow.DeSitter.Torus

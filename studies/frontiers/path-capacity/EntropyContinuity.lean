import Frontiers.path_capacity.extensions.Angles
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Continuity of the entropy in fixed finite dimension. Functional
calculus of -x log x is continuous even where the rank changes. There
is no need to choose continuous eigenvectors. -/
namespace PathMoments
open Real Matrix SignalInfo SignalRead Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {d : ℕ} {A : CMat (Fin d)}

theorem trace_entropy (h : A.IsHermitian) :
    (cfc Real.negMulLog A).trace.re = vNEntropy h := by
  rw [h.cfc_eq,IsHermitian.cfc,trace_mul_cycle,h.eigenvectorUnitary.property.1,
    Matrix.one_mul,trace_diagonal]
  simp [Complex.re_sum,negMulLog,vNEntropy,Finset.sum_neg_distrib]

theorem unit_spectrum (h : A.PosSemidef) (t : A.trace = 1) :
    spectrum ℝ A ⊆ Set.Icc (0:ℝ) 1 := by
  rw [h.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i,rfl⟩
  exact ⟨h.eigenvalues_nonneg _,(single_le_sum (fun j _ => h.eigenvalues_nonneg j)
    (mem_univ i)).trans (spectrum_sum _ t).le⟩

local instance : CStarAlgebra (CMat (Fin d)) := {}

theorem continuous_entropy {T : Type} [TopologicalSpace T] {F : T → CMat (Fin d)}
    (p : ∀ t, (F t).PosSemidef) (s : ∀ t, (F t).trace = 1) (h : Continuous F) :
    Continuous fun t => vNEntropy (p t).isHermitian := by
  have k := h.cfc isCompact_Icc Real.negMulLog (fun t => unit_spectrum (p t) (s t))
    Real.continuous_negMulLog.continuousOn (fun t => (p t).isHermitian.isSelfAdjoint)
  have u := Complex.continuous_re.comp k.matrix_trace
  simpa only [Function.comp_def,trace_entropy (p _).isHermitian] using u

end
end PathMoments

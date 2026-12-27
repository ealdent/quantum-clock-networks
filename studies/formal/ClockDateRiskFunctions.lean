import Formal.ClockDateReaderTwoSided

/-!
Evaluate scalar functions, even discontinuous ones, on the finite spectrum. The real trace counts multiplicities.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateRisk
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader
variable {f g : ℝ → ℝ} {x y η : ℝ} {R K : Mat Z}

theorem on_spec (a : A.IsHermitian) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) := by
  rw [a.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range a.eigenvalues).continuousOn _

theorem mul (a : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun x => f x * g x) A :=
  (cfc_mul f g A (on_spec a f) (on_spec a g)).symm

theorem via (a : A.PosSemidef) (e : ∀ x : ℝ, 0 ≤ x → f x = g x) :
    cfc f A = cfc g A := by
  apply cfc_congr
  intro x h
  rw [a.isHermitian.spectrum_real_eq_range_eigenvalues] at h
  obtain ⟨i,rfl⟩ := h
  exact e _ (a.eigenvalues_nonneg i)

theorem into (a : A.PosSemidef) (e : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) :
    (cfc f A).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply cfc_nonneg
  intro x h
  rw [a.isHermitian.spectrum_real_eq_range_eigenvalues] at h
  obtain ⟨i,rfl⟩ := h
  exact e _ (a.eigenvalues_nonneg i)

theorem sum_trace (a : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i, f (a.eigenvalues i) := by
  rw [a.cfc_eq,Matrix.IsHermitian.cfc,Matrix.trace_mul_cycle,
    unitary.coe_star_mul_self,one_mul,Matrix.trace_diagonal]
  simp [Function.comp_def,Complex.re_sum]

end ClockNetwork.DateRisk

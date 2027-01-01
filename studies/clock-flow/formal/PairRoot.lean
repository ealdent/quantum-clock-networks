import ClockFlow.SectorLift
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Unitary square roots for the controlled two-level construction.
A square root can be selected independently at every spectral point. -/
noncomputable section
namespace ClockFlow.TwoSite
open Cells Matrix Rungs
open scoped Matrix.Norms.L2Operator ComplexConjugate

section
local instance qubitCStar : CStarAlgebra (Matrix Bool Bool ℂ) := {}

theorem square_root {U : Qubit} (h : Reversible U) :
    ∃ V : Qubit, Reversible V ∧ V * V = U := by
  have g : U ∈ unitary (Matrix Bool Bool ℂ) := unitary.mem_iff.mpr h
  have norm : ∀ x ∈ spectrum ℂ U, ‖x‖ = 1 := by
    intro x hx
    have p := unitary.spectrum_subset_circle (𝕜 := ℂ) ⟨U,g⟩ hx
    simpa [Metric.mem_sphere] using p
  have hn := isStarNormal_of_mem_unitary g
  choose r hr using fun x : ℂ => IsAlgClosed.exists_pow_nat_eq x (by decide : 0<2)
  have c (f : ℂ → ℂ) : ContinuousOn f (spectrum ℂ U) := U.finite_spectrum.continuousOn _
  have u (x : ℂ) (hx : x ∈ spectrum ℂ U) : r x * star (r x) = 1 := by
    rw [← starRingEnd_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,← norm_pow,hr,norm x hx]
    simp
  refine ⟨cfc r U,?_,?_⟩
  · change star (cfc r U) * cfc r U = 1 ∧ cfc r U * star (cfc r U) = 1
    rw [← cfc_star,← cfc_mul _ _ U (c _) (c _),← cfc_mul _ _ U (c _) (c _),
      ← cfc_one ℂ U hn]
    exact ⟨cfc_congr (fun x hx => (mul_comm _ _).trans (u x hx)),cfc_congr u⟩
  rw [← cfc_mul _ _ U (c _) (c _)]
  exact (cfc_congr (g := id) (fun x _ => (pow_two _).symm.trans (hr x))).trans (cfc_id ℂ U hn)

end

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem rev_mul {U V : Local I} (h : Reversible U) (g : Reversible V) :
    Reversible (U*V) := by
  constructor
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,h.1,one_mul,g.1]
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc V,g.2,one_mul,h.2]

theorem rev_adjoint {U : Local I} (h : Reversible U) : Reversible Uᴴ := by
  simpa only [Reversible,conjTranspose_conjTranspose] using And.intro h.2 h.1

theorem rev_one : Reversible (1 : Local I) := by simp [Reversible]

end ClockFlow.TwoSite

import Formal.ClockDateRiskFunctions

/-!
An arbitrary linear symmetry of a Hermitian matrix preserves each eigenspace. Hence every real spectral function, including the inverse square root on the support, has the same symmetry.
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

def diag (a : Z → ℝ) := Matrix.diagonal fun i => (a i : ℂ)

theorem replace (a : Z → ℝ) (v : Commute H (diag a)) (f : ℝ → ℝ) :
    Commute H (diag (f ∘ a)) := by
  change H * _ = _ * H
  ext i j
  have e := congrArg (fun M : Mat Z => M i j) v.eq
  simp only [diag,Matrix.mul_diagonal,Matrix.diagonal_mul,Function.comp_apply] at e ⊢
  by_cases h : H i j = 0
  · simp [h]
  rw [mul_comm (H i j)] at e
  rw [Complex.ofReal_injective (mul_right_cancel₀ h e),mul_comm]

theorem rotate (W : ↥(unitary (Mat Z))) (H D : Mat Z) :
    Commute H (W.val * D * star W.val) ↔ Commute (star W.val * H * W.val) D := by
  constructor
  · intro p
    have e := congrArg (fun L : Mat Z => star W.val * L * W.val) p.eq
    change _ * _ = _ * _
    have cancel (X : Mat Z) : star W.val * (W.val * X) = X := by
      rw [← mul_assoc,unitary.coe_star_mul_self,one_mul]
    simp only [mul_assoc,unitary.coe_star_mul_self,mul_one,cancel] at e
    simpa only [mul_assoc] using e
  · intro p
    have e := congrArg (fun L : Mat Z => W.val * L * star W.val) p.eq
    change _ * _ = _ * _
    have ws : W.val * star W.val = 1 := W.property.2
    have cancel (X : Mat Z) : W.val * (star W.val * X) = X := by
      rw [← mul_assoc,ws,one_mul]
    simp only [mul_assoc,ws,mul_one,cancel] at e
    simpa only [mul_assoc] using e

theorem preserve (a : A.IsHermitian) (t : Commute H A) (f : ℝ → ℝ) :
    Commute H (cfc f A) := by
  have b : Commute H (cfc (id : ℝ → ℝ) A) := by rw [cfc_id ℝ A a.isSelfAdjoint]; exact t
  rw [a.cfc_eq,Matrix.IsHermitian.cfc,rotate] at b ⊢
  exact replace a.eigenvalues b f

end ClockNetwork.DateRisk

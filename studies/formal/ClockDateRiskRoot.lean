import Formal.ClockDateRiskInvariant

/-!
For every positive A, take the inverse square root on its support and zero on its kernel. Its two-sided product with A is a projection.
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

def mark (x : ℝ) : ℝ := if x = 0 then 0 else 1
def recip (x : ℝ) := (Real.sqrt x)⁻¹
def normal (A : Mat Z) := cfc recip A
def space (A : Mat Z) := cfc mark A

theorem pos (a : A.PosSemidef) : (normal A).PosSemidef :=
  into a fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem supp (a : A.PosSemidef) : (space A).PosSemidef :=
  into a fun _ _ => by unfold mark;split <;> norm_num

theorem square (a : A.PosSemidef) : space A * space A = space A := by
  rw [space,mul a.isHermitian]
  apply via a
  intro x _
  unfold mark
  split <;> norm_num

theorem fixes_sum (a : A.PosSemidef) : space A * A = A := by
  calc
    _ = cfc mark A * cfc (id : ℝ → ℝ) A := by rw [cfc_id ℝ A a.isHermitian.isSelfAdjoint]; rfl
    _ = cfc (id : ℝ → ℝ) A := by
      rw [mul a.isHermitian]
      apply via a
      intro x _
      by_cases h : x = 0 <;> simp [mark,h]
    _ = A := cfc_id ℝ A a.isHermitian.isSelfAdjoint

theorem polar (a : A.PosSemidef) : normal A * A = cfc Real.sqrt A := by
  calc
    _ = cfc recip A * cfc (id : ℝ → ℝ) A := by rw [cfc_id ℝ A a.isHermitian.isSelfAdjoint]; rfl
    _ = _ := by
      rw [mul a.isHermitian]
      apply via a
      intro x hx
      rcases hx.eq_or_lt with b|b
      · simp [← b,recip]
      simp only [id_eq,recip]
      calc
        _ = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) := by rw [Real.mul_self_sqrt hx]
        _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.2 b).ne',one_mul]

theorem normalize (a : A.PosSemidef) : normal A * A * normal A = space A := by
  rw [polar a,normal,space,mul a.isHermitian]
  apply via a
  intro x hx
  rcases hx.eq_or_lt with b|b
  · simp [← b,recip,mark]
  simp [recip,mark,b.ne',(Real.sqrt_pos.2 b).ne']

end ClockNetwork.DateRisk

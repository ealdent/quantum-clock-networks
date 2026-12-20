import Formal.ClockDateRiskDefect

/-!
If the sum of ordered overlaps of the projectors is at most η², every occupied eigenvalue of their sum lies between 1−η and 1+η. Zeros outside the occupied space need no lower bound.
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

theorem deviation (a : A.IsHermitian) :
    scatter A = ∑ i, (a.eigenvalues i - mark (a.eigenvalues i))^2 := by
  have t : A - space A = cfc (fun x => id x - mark x) A := by
    rw [cfc_sub (id : ℝ → ℝ) mark A (on_spec a id) (on_spec a mark),
      cfc_id ℝ A a.isSelfAdjoint]
    rfl
  simp only [scatter,t,mul a,sum_trace a,pow_two,id_eq]

theorem eigen (h : Family P) (p : 0 ≤ η) (s : loss (base P) ≤ η^2)
    (i : Z) : let x := (sum_pos h).isHermitian.eigenvalues i
              x = 0 ∨ 1-η ≤ x ∧ x ≤ 1+η := by
  let a := (sum_pos h).isHermitian
  let f := fun j => (a.eigenvalues j - mark (a.eigenvalues j))^2
  have t := single_le_sum (f:=f) (s:=univ) (fun j _ => sq_nonneg _) (mem_univ i)
  have v : f i ≤ η^2 := t.trans ((deviation a).symm.le.trans ((range h).trans s))
  by_cases e : a.eigenvalues i = 0
  · exact Or.inl e
  right
  simp only [f,mark,if_neg e] at v
  rw [← sq_abs] at v
  have u := abs_le.mp (le_of_sq_le_sq v p)
  change _ ≤ a.eigenvalues i ∧ a.eigenvalues i ≤ _
  constructor <;> linarith

theorem upper (h : Family P) (p : 0 ≤ η) (s : loss (base P) ≤ η^2) :
    base P ≤ (1+η) • (1 : Mat Z) := by
  have a := (sum_pos h).isHermitian
  have b : ∀ x ∈ spectrum ℝ (base P), 0 ≤ (fun t => 1+η-id t) x := by
    intro x v
    rw [a.spectrum_real_eq_range_eigenvalues] at v
    obtain ⟨i,rfl⟩ := v
    rcases eigen h p s i with q | q
    · exact sub_nonneg.mpr (q.trans_le (by linarith))
    exact sub_nonneg.mpr q.2
  have t := cfc_nonneg b
  rw [cfc_sub (fun _ => 1+η) (id : ℝ → ℝ) (base P)
    (on_spec a _) (on_spec a _),cfc_id ℝ _ a.isSelfAdjoint,
    cfc_const _ _ a.isSelfAdjoint,Algebra.algebraMap_eq_smul_one] at t
  exact sub_nonneg.mp t

end ClockNetwork.DateRisk

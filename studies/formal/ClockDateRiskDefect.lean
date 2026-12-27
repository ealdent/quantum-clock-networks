import Formal.ClockDateRiskSize

/-!
The sum of pairwise projector overlaps is the squared spectral deviation on the occupied subspace plus an integer. That integer counts lost dimensions and vanishes below unit overlap.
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

def loss (A : Mat Z) := (A*A).trace.re - A.trace.re
def scatter (A : Mat Z) :=
  ((A-space A)*(A-space A)).trace.re

theorem ranks (a : A*A = A) : ∃ n : ℕ, A.trace.re = n := by
  have h : LinearMap.IsProj (LinearMap.range (op A)) (op A) := by
    refine ⟨fun v => ⟨v,rfl⟩,?_⟩
    rintro _ ⟨v,rfl⟩
    unfold op
    rw [← Matrix.toLin'_mul_apply,a]
  have e := h.trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Z),
    LinearMap.toMatrix_eq_toMatrix',op,LinearMap.toMatrix'_toLin'] at e
  exact ⟨_,by rw [e,Complex.natCast_re]⟩

theorem integral (h : Family P) : ∃ n : ℕ, (base P).trace.re = n := by
  choose r g using fun i => ranks (h.proj i)
  refine ⟨∑ i, r i,?_⟩
  simp only [base,Matrix.trace_sum,Complex.re_sum,g,Nat.cast_sum]

theorem dispersion (a : A.PosSemidef) : 0 ≤ scatter A ∧
    scatter A = loss A - (A.trace.re-(space A).trace.re) := by
  refine ⟨nonneg_trace (form (a.isHermitian.sub (supp a).isHermitian)),?_⟩
  have r := congrArg Matrix.conjTranspose (fixes_sum a)
  rw [Matrix.conjTranspose_mul,a.isHermitian.eq,(supp a).isHermitian.eq] at r
  simp only [scatter,sub_mul,mul_sub,r,fixes_sum a,square a,Matrix.trace_sub,
    Complex.sub_re,loss]

theorem range (h : Family P) : scatter (base P) ≤ loss (base P) := by
  rw [(dispersion (sum_pos h)).2]
  exact sub_le_self _ (sub_nonneg.mpr (size h))

theorem independent (h : Family P) (p : loss (base P) < 1) :
    (space (base P)).trace.re = (base P).trace.re := by
  obtain ⟨n,en⟩ := integral h
  obtain ⟨m,em⟩ := ranks (square (sum_pos h))
  obtain ⟨a,b⟩ := dispersion (sum_pos h)
  refine le_antisymm (size h) ?_
  have t : (n:ℝ) < (m:ℝ)+1 := by rw [← en,← em]; linarith
  have u : n < m+1 := by exact_mod_cast t
  rw [em,en]
  exact_mod_cast Nat.le_of_lt_succ u

end ClockNetwork.DateRisk

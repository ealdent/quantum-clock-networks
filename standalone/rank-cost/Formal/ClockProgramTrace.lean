import Formal.ClockBinaryPurityTrace

/-!
An unnormalized sum of rays for any positive matrix and a trace bound
for two positive matrices. No simultaneous eigenbasis is required.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ProgramPacking
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates
open scoped ComplexOrder MatrixOrder
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]

theorem rays {A : Mat X} (h : A.PosSemidef) :
    ∃ v : X → X → ℂ, A = ∑ i, ray (v i) := by
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨fun i x => star (B i x),?_⟩
  ext i j
  simp [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.sum_apply,ray,Matrix.vecMulVec_apply]

theorem trace_product {A B : Mat X} (h : A.PosSemidef) (g : B.PosSemidef) :
    0 ≤ (A*B).trace.re ∧ (A*B).trace.re ≤ A.trace.re * B.trace.re := by
  obtain ⟨u,rfl⟩ := rays h
  obtain ⟨v,rfl⟩ := rays g
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,trace_ray,
    BinaryPurity.trace_product,Complex.re_sum,Complex.ofReal_re]
  constructor
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => Readout.cauchy _ _

theorem distinguish {F σ : Mat X} (h : F.PosSemidef) (s : State σ) :
    (F*σ).trace.re ≤ F.trace.re := by
  simpa [s.normalized] using (trace_product h s.positive).2

end ClockNetwork.ProgramPacking

import Formal.ClockDateReaderPOVM

/-!
If a positive matrix fixes the designated state's support, the error of its measurement element is bounded by the weight of all other tests on that same state.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateReader
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}


theorem expectation (a : A.PosSemidef) (q : State ρ) :
    3 ≤ 2*(factor A * ρ).trace.re + (A * ρ).trace.re := by
  have g := (ProgramPacking.trace_product (tangent a) q.positive).1
  simp only [sub_mul,add_mul,one_mul,Matrix.trace_sub,Matrix.trace_add,q.normalized,
    Complex.sub_re,Complex.add_re,Complex.one_re] at g
  linarith only [g]

theorem fixes (b : B.PosSemidef) (q : State ρ) (e : B*ρ = ρ) : ρ*B = ρ := by
  have t := congrArg Matrix.conjTranspose e
  rwa [Matrix.conjTranspose_mul,b.isHermitian.eq,q.positive.isHermitian.eq] at t

theorem bound (a : A.PosSemidef) (b : B.PosSemidef) (q : State ρ) (e : B*ρ = ρ) :
    1 - (factor A*B*factor A*ρ).trace.re ≤ (A*ρ).trace.re - 1 := by
  have g := (ProgramPacking.trace_product (centered a b) q.positive).1
  have v : ((factor A-1)*B*(factor A-1))*ρ =
      factor A*B*factor A*ρ - B*(factor A*ρ) - factor A*ρ + ρ := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,Matrix.mul_assoc,e]
    abel
  rw [v,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_mul_comm B,Matrix.mul_assoc (factor A) ρ B,fixes b q e,
    q.normalized,Complex.add_re,Complex.sub_re,Complex.sub_re,Complex.one_re] at g
  linarith only [g,expectation a q]

theorem error (h : ∀ i, (P i).PosSemidef) (q : State ρ) (e : P i*ρ = ρ) (o : I) :
    1-probability (reader P o i) ρ ≤ (base P * ρ).trace.re - 1 := by
  have t := (ProgramPacking.trace_product (extra h o i) q.positive).1
  rw [probability,reader,op,LinearMap.toMatrix'_toLin',filled,add_mul,
    Matrix.trace_add,Complex.add_re,part]
  linarith only [t,bound (positive h) (h i) q e]

end ClockNetwork.DateReader

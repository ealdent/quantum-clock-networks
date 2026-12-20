import Formal.ClockDateRiskSupports

/-!
The trace of a positive sum's support cannot exceed the sum of the ranks of its projecting summands. The proof trades a contraction against its adjoint, so no choice of coordinates on the support is needed.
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

theorem nonneg_trace (a : A.PosSemidef) : 0 ≤ A.trace.re :=
  (Complex.nonneg_iff.mp a.trace_nonneg).1

theorem contract (a : (1-A*A.conjTranspose).PosSemidef) :
    (1-A.conjTranspose*A).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self A
  have k := form (Matrix.isHermitian_one.sub h.isHermitian)
  have t := a.conjTranspose_mul_mul_same A
  convert k.add t using 1
  noncomm_ring

def raw (P : I → Mat Z) (i : I) := normal (base P) * P i * normal (base P)

theorem raw_pos (h : Family P) (i : I) : (raw P i).PosSemidef := by
  simpa only [(pos (sum_pos h)).isHermitian.eq,raw] using
    (h.pos i).mul_mul_conjTranspose_same (normal (base P))

theorem assemble (h : Family P) : ∑ i, raw P i = space (base P) := by
  simp only [raw,← sum_mul,← mul_sum]
  exact normalize (sum_pos h)

theorem raw_le (h : Family P) (i : I) : (1-raw P i).PosSemidef := by
  have t := single_le_sum (f:=raw P) (fun j _ => (raw_pos h j).nonneg) (mem_univ i)
  rw [assemble h] at t
  exact Matrix.nonneg_iff_posSemidef.mp <| sub_nonneg.mpr <|
    t.trans (sub_nonneg.mp (uncovered (sum_pos h)).nonneg)

theorem capacity (h : Family P) (i : I) :
    (raw P i).trace.re ≤ (P i).trace.re := by
  let X := normal (base P) * P i
  have e : X * X.conjTranspose = raw P i := by
    unfold X raw
    rw [Matrix.conjTranspose_mul,(h.pos i).isHermitian.eq,
      (pos (sum_pos h)).isHermitian.eq,← mul_assoc,mul_assoc _ (P i) (P i),h.proj]
  have s := contract (A:=X) (by rw [e]; exact raw_le h i)
  have a : X * P i = X := by unfold X;rw [mul_assoc,h.proj]
  have b := congrArg Matrix.conjTranspose a
  rw [Matrix.conjTranspose_mul,(h.pos i).isHermitian.eq] at b
  have w := s.mul_mul_conjTranspose_same (P i)
  rw [(h.pos i).isHermitian.eq,mul_sub,mul_one,← mul_assoc,b,sub_mul,h.proj,mul_assoc,a] at w
  rw [← e,Matrix.trace_mul_comm]
  simpa only [Matrix.trace_sub,Complex.sub_re,sub_nonneg] using nonneg_trace w

theorem size (h : Family P) : (space (base P)).trace.re ≤ (base P).trace.re := by
  have w := sum_le_sum (s:=univ) fun i _ => capacity h i
  rwa [← Complex.re_sum,← Matrix.trace_sum,assemble h,← Complex.re_sum,← Matrix.trace_sum] at w

end ClockNetwork.DateRisk

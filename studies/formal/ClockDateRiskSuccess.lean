import Formal.ClockDateRiskReader

/-!
Bounding the sum of conditional errors of the square-root measurement from above needs just one completed square per projector.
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

def risk (P : I → Mat Z) (M : I → Operator Z) :=
  ∑ i, ((P i).trace.re - probability (M i) (P i))

theorem center (b : B.PosSemidef) (e : B*B = B) (a : A.IsHermitian) :
    2*(A*B).trace.re - B.trace.re ≤ (A*B*A*B).trace.re := by
  have g := b.mul_mul_conjTranspose_same (A-1)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,a.eq] at g
  have u := (ProgramPacking.trace_product g b).1
  have w : (A-1)*B*(A-1)*B = A*B*A*B - B*(A*B) - A*B + B := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,mul_assoc,e]
    abel
  rw [w,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_mul_comm B,
    mul_assoc A B B,e,Complex.add_re,Complex.sub_re,Complex.sub_re] at u
  linarith only [u]

theorem local_bound (h : Family P) (o i : I) :
    (P i).trace.re - probability (pretty P o i) (P i) ≤
      2*((P i).trace.re - (normal (base P)*P i).trace.re) := by
  have g := (ProgramPacking.trace_product (extra h o i) (h.pos i)).1
  have w := center (h.pos i) (h.proj i) (pos (sum_pos h)).isHermitian
  rw [probability,pretty,op,LinearMap.toMatrix'_toLin',fill,add_mul,
    Matrix.trace_add,Complex.add_re,raw]
  linarith only [g,w]

theorem total (h : Family P) (o : I) : risk P (pretty P o) ≤ 2*deficit (base P) := by
  have t := sum_le_sum (s:=univ) fun i _ => local_bound h o i
  rw [← mul_sum,sum_sub_distrib (f:=fun i => (P i).trace.re)
    (g:=fun i => (normal (base P) * P i).trace.re),← Complex.re_sum,← Matrix.trace_sum,
    ← Complex.re_sum,← Matrix.trace_sum,← mul_sum,← base,polar (sum_pos h)] at t
  exact t

theorem achievable (h : Family P) (p : 0 ≤ η) (q : η < 1)
    (e : loss (base P) ≤ η^2) (o : I) :
    (1+Real.sqrt (1-η))^2 * risk P (pretty P o) ≤ loss (base P) :=
  (mul_le_mul_of_nonneg_left (total h o) (sq_nonneg _)).trans (distance h p q e)

end ClockNetwork.DateRisk

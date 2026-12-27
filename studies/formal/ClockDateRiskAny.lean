import Formal.ClockDateRiskDual

/-!
Test the operator inequality against each outcome of any POVM. The sum of all off-target masses is exactly the total error, with a favorable correction for a deficient span.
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

theorem mass (h : Reservoir.POVM M) (A : Mat Z) :
    ∑ i, probability (M i) A = A.trace.re := by
  simp only [probability,← Complex.re_sum,← Matrix.trace_sum,← sum_mul,
    ← map_sum,h.2,LinearMap.toMatrix'_one,one_mul]

theorem expense (h : Reservoir.POVM M) (P : I → Mat Z) (A : Mat Z) :
    ∑ i, probability (M i) (A-P i) = risk P M + (A.trace.re - (base P).trace.re) := by
  have z (i : I) : probability (M i) (A-P i) =
      probability (M i) A - probability (M i) (P i) := by
    rw [probability,probability,probability,mul_sub,Matrix.trace_sub,Complex.sub_re]
  simp only [z,sum_sub_distrib,mass h,risk,base,Matrix.trace_sum,Complex.re_sum]
  abel

theorem each (h : Family P) (d : Reservoir.POVM M) (p : 0 < x)
    (u : base P ≤ x^2 • (1 : Mat Z)) (i : I) :
    let A := base P
    let D := A-space A
    probability (M i) (D*D) ≤
      x*(1+x) * probability (M i) (A-P i) + (1+x)*probability (M i) (space A-P i) := by
  have s := (sub_le_self (base P) (h.pos i).nonneg).trans u
  have t := weighted (others h i) (rest h i).1 (rest h i).2 p s
  rw [sub_sub_sub_cancel_right] at t
  have g := (Frozen.interval t (d.1 i)).1
  rw [probability,mul_sub,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_sub,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Complex.real_smul,Complex.real_smul,
    Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,sub_nonneg] at g
  exact g

theorem lower (h : Family P) (d : Reservoir.POVM M) (p : 0 < x)
    (u : base P ≤ x^2 • (1 : Mat Z)) :
    loss (base P) ≤ (1+x)^2 * risk P M := by
  have v := sum_le_sum (s:=univ) fun i _ => each h d p u i
  rw [mass d,sum_add_distrib,← mul_sum,← mul_sum,expense d,expense d,
    sub_self,add_zero] at v
  have e := (dispersion (sum_pos h)).2
  unfold scatter at e
  rw [e] at v
  linarith only [v,mul_nonneg p.le (sub_nonneg.mpr (size h))]

theorem necessary (h : Family P) (d : Reservoir.POVM M) (p : 0 ≤ η)
    (e : loss (base P) ≤ η^2) :
    loss (base P) ≤ (1+Real.sqrt (1+η))^2 * risk P M := by
  have z : 0 < 1+η := by linarith
  apply lower h d (Real.sqrt_pos.mpr z)
  rw [Real.sq_sqrt z.le]
  exact upper h p e

end ClockNetwork.DateRisk

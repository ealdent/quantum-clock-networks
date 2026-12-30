import GravInsertionNoise

/-! # A finite lower bound for the Gaussian norm of every representative-dependent insertion -/
noncomputable section
namespace ADM.Quantum.HalfFock.Insertion
open TorusSpace Polynomial Variance Moments
open scoped ComplexConjugate Topology InnerProductSpace
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 248000
set_option synthInstance.maxSize 2380

def probeSum (q : ℂ[X]) (n : ℕ) := ∑ i ∈ Finset.range n, probeAt (Moments.axis i) q

theorem probeSum_poly (q : ℂ[X]) (n : ℕ) : poly (probeSum q n) = (n:ℂ) • q := by
  simp only [probeSum,map_sum,poly_probe (axis_unit _),Finset.sum_const,
    Finset.card_range,Nat.cast_smul_eq_nsmul]

def errorSum (a : ℝ) (q : ℂ[X]) (n : ℕ) := ∑ i ∈ Finset.range n, residual a q i

theorem errorSum_var (a : ℝ) (q : ℂ[X]) (n : ℕ) :
    moment a (adj (errorSum a q n) * errorSum a q n) = (n:ℂ) * diagonal a q := by
  have e (i : ℕ) (hi : i ∈ Finset.range n) :
      ∑ j ∈ Finset.range n, moment a (adj (residual a q i) * residual a q j) =
        diagonal a q := by
    simp only [residual_pair,Finset.sum_ite_eq,if_pos hi]
  simp only [errorSum,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_congr rfl e,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem errorSum_eval (a : ℝ) (q : ℂ[X]) (n : ℕ) (c : P) :
    moment a (c * errorSum a q n) =
      moment a (c * probeSum q n) - (n:ℂ)*q.eval ((a:ℂ)^2) * moment a c := by
  simp only [errorSum,residual,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ,probeSum]
  rw [mul_sub,mul_smul_comm,mul_comm c (lit _),lit_mul,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,mul_assoc]

theorem cost (a : ℝ) (q : ℂ[X]) (n : ℕ) (c : P) :
    ‖moment a (c * probeSum q n) - (n:ℂ)*q.eval ((a:ℂ)^2) * moment a c‖^2 ≤
      ((n:ℝ) * (diagonal a q).re) * (moment a (adj c * c)).re := by
  have h := schwarz a c (errorSum a q n)
  rw [errorSum_eval,errorSum_var,mul_comm (moment _ _).re,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero] at h
  exact h

theorem diagonal_nonneg (a : ℝ) (q : ℂ[X]) : 0 ≤ (diagonal a q).re := by
  have e := errorSum_var a q 1
  rw [Nat.cast_one,one_mul] at e
  rw [← e,square_norm]
  exact sq_nonneg _
#print axioms probeSum_poly
#print axioms errorSum_var
#print axioms errorSum_eval
#print axioms cost
#print axioms diagonal_nonneg
end ADM.Quantum.HalfFock.Insertion

import GravStationaryStates

/-! Exact empirical variance moments for independent orthonormal smearings. -/
noncomputable section
namespace ADM.Quantum.GravStationary.Ordered
open Polynomial HalfFock HalfFock.Moments HalfFock.Variance
open scoped NNReal
open Filter Topology
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

/-- Sum of squares over a finite smooth orthonormal family. -/
def squares (n : ℕ) : P := ∑ i ∈ Finset.range n, field (axis i) ^ 2

private theorem derivative_sq (n i : ℕ) (hi : i ∈ Finset.range n) :
    d (axis i) (squares n) = (2:ℂ) • field (axis i) := by
  rw [squares,map_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [sq,d_mul,d_field,axis_unit,lit_one,mul_one,one_mul,two_smul]
  · intro j _ he
    rw [sq,d_mul,d_field,axis_orth he]
    have hz : lit 0 = 0 := rfl
    rw [hz,zero_mul,mul_zero,zero_add]

def radial (n : ℕ) (p : P) := ∑ i ∈ Finset.range n, field (axis i) * d (axis i) p

private theorem radial_mul (n : ℕ) (p q : P) :
    radial n (p*q) = radial n p * q + p * radial n q := by
  rw [radial,radial,radial,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [d_mul,mul_add,mul_assoc,mul_left_comm (field _) p]

theorem radial_pow (n m : ℕ) :
    radial n (squares n ^ m) = (2*(m:ℂ)) • squares n ^ m := by
  induction m with
  | zero => simp [radial,d_one]
  | succ m ih =>
    have hq : radial n (squares n) = (2:ℂ) • squares n := by
      rw [radial,squares,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      change field (axis i) * d (axis i) (squares n) = _
      rw [derivative_sq n i hi,mul_smul_comm,sq]
    rw [pow_succ,radial_mul,ih,hq,smul_mul_assoc,mul_smul_comm,
      ← add_smul,Nat.cast_succ,mul_add,mul_one]

theorem squares_step (n m : ℕ) :
    poly (squares n ^ (m+1)) = ((n:ℂ)+2*m) • (X * poly (squares n ^ m)) := by
  let p := squares n ^ m
  have he : squares n ^ (m+1) = ∑ i ∈ Finset.range n, field (axis i) * (field (axis i) * p) := by
    rw [pow_succ']
    change squares n * p = _
    simp only [squares,Finset.sum_mul,sq,mul_assoc]
  rw [he,map_sum]
  simp_rw [poly_step]
  rw [← Finset.mul_sum,← map_sum]
  have hd : ∑ i ∈ Finset.range n, d (axis i) (field (axis i) * p) =
      ((n:ℂ)+2*m) • p := by
    simp_rw [d_step,axis_unit,one_smul]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,add_smul,Nat.cast_smul_eq_nsmul]
    exact congrArg (n • p + ·) (radial_pow n m)
  rw [hd,map_smul,mul_smul_comm]

#print axioms squares_step
end ADM.Quantum.GravStationary.Ordered

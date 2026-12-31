import SliceContactBound

/-! # A two-time estimate for readings normalized by an operator-valued scale -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


/-- Squared size of the two-time commutator. -/
def defect {A : Type*} [NormedRing A] (Y Z : A) := ‖Y * Z - Z * Y‖^2

variable {A : Type*} [NormedRing A] {D N Y V Z : A}

theorem defect_swap (Y Z : A) : defect Y Z = defect Z Y := by
  rw [defect,defect,norm_sub_rev]

def conditioning (V Y : A) : ℝ := ‖V‖^2 * (1 + ‖Y‖^2)

theorem conditioning_nonneg (V Y : A) : 0 ≤ conditioning V Y := by
  unfold conditioning
  positivity

theorem ratio_identity (h : D * Y = N) (hi : V * D = 1) (Z : A) :
    Y * Z - Z * Y = V * ((N * Z - Z * N) - (D * Z - Z * D) * Y) := by
  have he : (N * Z - Z * N) - (D * Z - Z * D) * Y = D * (Y * Z - Z * Y) := by
    rw [← h,sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
    abel
  rw [he,← mul_assoc,hi,one_mul]

private theorem pair_bound {x y k : ℝ} :
    (x+y*k)^2 ≤ (1+k^2) * (x^2+y^2) := by
  linarith only [sq_nonneg (x*k-y)]

/-- A normalized reading requires just a bounded left inverse on this
slice. No commutation of the scale with the reading is assumed. -/
theorem ratio_bound (h : D * Y = N) (hi : V * D = 1) (Z : A) :
    defect Y Z ≤ conditioning V Y * (defect N Z + defect D Z) := by
  let L := N * Z - Z * N
  let M := D * Z - Z * D
  have he : ‖Y * Z - Z * Y‖ ≤ ‖V‖ * (‖L‖ + ‖M‖ * ‖Y‖) := by
    rw [ratio_identity h hi]
    exact (norm_mul_le V _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le L (M * Y)).trans (add_le_add_left (norm_mul_le M Y) _)) (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  rw [mul_pow,conditioning,mul_assoc]
  exact mul_le_mul_of_nonneg_left pair_bound (sq_nonneg _)

theorem ratio_pair {D' N' Y' V' : A} (h : D * Y = N) (hi : V * D = 1)
    (h' : D' * Y' = N') (hi' : V' * D' = 1) :
    defect Y Y' ≤ conditioning V Y * (conditioning V' Y' *
      ((defect N N' + defect N D') + (defect D N' + defect D D'))) := by
  refine (ratio_bound h hi Y').trans (mul_le_mul_of_nonneg_left ?_ (conditioning_nonneg V Y))
  rw [mul_add,defect_swap N Y',defect_swap D Y',defect_swap N N',defect_swap N D',
    defect_swap D N',defect_swap D D']
  exact add_le_add (ratio_bound h' hi' _) (ratio_bound h' hi' _)
#print axioms defect_swap
#print axioms conditioning_nonneg
#print axioms ratio_identity
#print axioms ratio_bound
#print axioms ratio_pair

end ADM.Slice

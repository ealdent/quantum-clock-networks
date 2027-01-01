import LatticeQuotientAction

/-! A positive definite invariant quadratic form. It dominates the chart's
product norm and differentiates as a continuous bilinear pairing. -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Filter Set
open LocalHessian (phase)
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

variable {S : Finset Site} {s c : ℝ}

def dotCoord (x y : Coord S) : ℝ := ∑ i : ↥S, ∑ b : Fin 2, x i b * y i b

def euclideanLin (S : Finset Site) : Input S →ₗ[ℝ] Input S →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : Input S => x.1 * y.1 +
    dotCoord x.2.1 y.2.1 + dotCoord x.2.2 y.2.2)
    (by intros; simp [dotCoord, add_mul, Finset.sum_add_distrib]; ring)
    (by intros; simp [dotCoord, mul_assoc, mul_add, Finset.mul_sum, -Fin.sum_univ_two])
    (by intros; simp [dotCoord, mul_add, Finset.sum_add_distrib]; ring)
    (by intros; simp [dotCoord, mul_left_comm, mul_add, Finset.mul_sum, -Fin.sum_univ_two])

def euclidean (S : Finset Site) : Input S →L[ℝ] Input S →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (euclideanLin S))

theorem euclidean_apply (x y : Input S) : euclidean S x y = x.1 * y.1 +
    dotCoord x.2.1 y.2.1 + dotCoord x.2.2 y.2.2 := rfl

theorem euclidean_symm (x y : Input S) : euclidean S x y = euclidean S y x := by
  simp only [euclidean_apply,dotCoord,mul_comm]

theorem dotCoord_orbit (u : Point) (x y : Coord S) :
    dotCoord (orbit u x) (orbit u y) = dotCoord x y := by
  simpa only [coordinate_sum,dotCoord,Fin.sum_univ_two] using orbit_coordinates u x y

theorem euclidean_act (u : Point) (x y : Input S) :
    euclidean S (act u x) (act u y) = euclidean S x y := by
  simp only [euclidean_apply,act_apply,action,dotCoord_orbit]

theorem dotCoord_coercive (x : Coord S) : ‖x‖ ^ 2 ≤ dotCoord x x := by
  have h : 0 ≤ dotCoord x x :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _
  apply (Real.sqrt_le_sqrt_iff h).mp
  rw [Real.sqrt_sq (norm_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun b => ?_
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs, sq_abs, pow_two]
  have a : x i b * x i b ≤ ∑ e, x i e * x i e :=
    Finset.single_le_sum (f := fun e => x i e * x i e) (fun e _ => mul_self_nonneg _)
      (Finset.mem_univ b)
  exact a.trans (Finset.single_le_sum (f := fun k => ∑ e, x k e * x k e)
    (fun k _ => Finset.sum_nonneg fun e _ => mul_self_nonneg _) (Finset.mem_univ i))

theorem euclidean_coercive (x : Input S) : ‖x‖ ^ 2 ≤ euclidean S x x := by
  have h := dotCoord_coercive x.2.1
  have k := dotCoord_coercive x.2.2
  rw [euclidean_apply, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs]
  have hz := sq_nonneg x.1
  have h₁ := sq_nonneg ‖x.2.1‖
  have h₂ := sq_nonneg ‖x.2.2‖
  rcases max_choice |x.1| (max ‖x.2.1‖ ‖x.2.2‖) with he|he
  · rw [he,sq_abs]
    nlinarith
  rw [he]
  rcases max_choice ‖x.2.1‖ ‖x.2.2‖ with he'|he' <;> rw [he'] <;> nlinarith

theorem euclidean_zero (x : Input S) : euclidean S x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply norm_eq_zero.mp
    nlinarith [euclidean_coercive x]
  · rintro rfl
    simp

theorem euclidean_derivative {x : ℝ → Input S} {v : Input S} {a : ℝ}
    (h : HasDerivAt x v a) :
    HasDerivAt (fun r => euclidean S (x r) (x r)) (2 * euclidean S (x a) v) a := by
  have he := ((euclidean S).hasFDerivAt.comp_hasDerivAt a h).clm_apply h
  simpa only [Function.comp_apply, euclidean_symm v (x a), two_mul] using he

#print axioms euclidean_coercive
#print axioms euclidean_derivative
end ADM.Quantum.LatticeChart

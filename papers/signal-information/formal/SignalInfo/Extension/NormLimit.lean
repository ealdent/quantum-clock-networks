import Mathlib.Analysis.Normed.Group.Tannery
import SignalInfo.Extension.Lift

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {b : HilbertBasis ℕ ℂ H} {A : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem hilbertBound (a : HS b A) : ‖A‖ ≤ Real.sqrt (∑' i, ‖A (b i)‖^2) := by
  apply A.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  have l := ((A.continuous.tendsto _).comp (b.hasSum_repr x)).norm
  apply le_of_tendsto' l
  intro s
  simp only [Function.comp_apply,map_sum,map_smul,b.repr_apply_apply]
  apply le_trans (norm_sum_le _ _)
  simp only [norm_smul]
  rw [mul_comm (Real.sqrt _)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  have u := (parsevalSq b x).summable.sum_le_tsum s (fun _ _ => sq_nonneg _)
  rw [(parsevalSq b x).tsum_eq] at u
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul u (Summable.sum_le_tsum s (fun _ _ => sq_nonneg _) a)
      (by positivity) (sq_nonneg _))

theorem approxHS (a : HS b A) :
    Tendsto (fun m => A * projOp b m) atTop (𝓝 A) := by
  let f (m i : ℕ) := ‖(A * projOp b m - A) (b i)‖^2
  have bound (m i) : ‖f m i‖ ≤ ‖A (b i)‖^2 := by
    simp only [f,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,projBasis]
    split <;> simp
  have t (i : ℕ) : Tendsto (fun m => f m i) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    exact (eventually_gt_atTop i).mono fun m hm => by simp [f,projBasis,hm]
  have e := tendsto_tsum_of_dominated_convergence a t (Eventually.of_forall bound)
  rw [tsum_zero] at e
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have u := e.sqrt
  rw [Real.sqrt_zero] at u
  exact squeeze_zero (fun _ => norm_nonneg _) (fun m =>
    hilbertBound (b := b) (A := A * projOp b m - A) (Summable.of_norm_bounded a (bound m))) u

theorem projStar (b : HilbertBasis ℕ ℂ H) (m : ℕ) : star (projOp b m) = projOp b m := by
  rw [projOp,← map_star,star_one]

theorem normLimit (a : 0 ≤ A) (h : HS b (CFC.sqrt A)) :
    Tendsto (fun m => liftHom b m (cornerOp b A m)) atTop (𝓝 A) := by
  have t := approxHS h
  have e : star (CFC.sqrt A) = CFC.sqrt A := saRoot _
  simpa only [liftCorner,StarMul.star_mul,projStar,e,← mul_assoc,
    mul_assoc (projOp b _) (CFC.sqrt A) (CFC.sqrt A),CFC.sqrt_mul_sqrt_self _ a]
    using t.star.mul t

end SignalRead.Extension

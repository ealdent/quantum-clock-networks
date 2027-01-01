import GravConditionalFlow

/-! # Strong Schrödinger derivative on the maximal energy domain -/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

/-- Graph of multiplication by kθ, including k = 0. -/
def Energy (k : ℝ) (v w : Weighted) : Prop := ∀ᵐ z ∂μ, w z = ((k:ℂ) * z) * v z

theorem Energy.unique {k : ℝ} {v w u : Weighted} (h : Energy k v w) (g : Energy k v u) :
    w = u := by
  apply Lp.ext
  filter_upwards [h,g] with z a b
  rw [a,b]

theorem Energy.rotate {k : ℝ} {v w : Weighted} (h : Energy k v w) (a : ℝ) :
    Energy k (rotate a v) (rotate a w) := by
  filter_upwards [h,rotate_ae a v,rotate_ae a w] with z e p q
  rw [q,p,e,mul_left_comm]

theorem energy_poly (k : ℝ) (p : ℂ[X]) : Energy k (WJ p) ((k:ℂ) • WJ (X*p)) := by
  filter_upwards [Lp.coeFn_smul (k:ℂ) (WJ (X*p)),WJ_ae p,WJ_ae (X*p)] with z a b c
  rw [a,Pi.smul_apply,smul_eq_mul,b,c,eval_mul,eval_X,mul_assoc]

variable {k : ℝ} {v w : Weighted}

private theorem point_derivative (t z : ℝ) (h : w z = ((k:ℂ) * z) * v z) :
    HasDerivAt (fun s : ℝ => phase (k*s) z * v z)
      (-Complex.I * (phase (k*t) z * w z)) t := by
  apply ((phase_derivative k t z).mul_const (v z)).congr_deriv
  rw [h]
  ring

private def diff (k t : ℝ) (v w : Weighted) (s z : ℝ) : ℂ :=
  s⁻¹ • (phase (k*(t+s)) z * v z - phase (k*t) z * v z) -
    (-Complex.I * (phase (k*t) z * w z))

private theorem diff_bound (t z : ℝ) (h : w z = ((k:ℂ) * z) * v z) {s : ℝ} (hs : s ≠ 0) :
    ‖diff k t v w s z‖^2 ≤ 4*‖w z‖^2 := by
  have he (y : ℝ) : ‖-Complex.I * (phase (k*y) z * w z)‖ ≤ ‖w z‖ := by
    rw [norm_mul,norm_neg,Complex.norm_I,one_mul,norm_mul,phase_norm,one_mul]
  have a := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (point_derivative y z h).hasDerivWithinAt) (fun y _ => he y)
    (mem_univ t) (mem_univ (t+s))
  rw [add_sub_cancel_left] at a
  have b : ‖s⁻¹ • (phase (k*(t+s)) z*v z - phase (k*t) z*v z)‖ ≤ ‖w z‖ := by
    rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hs),mul_comm ‖s‖]
    exact a
  have d : ‖diff k t v w s z‖ ≤ ‖w z‖ + ‖w z‖ :=
    (norm_sub_le _ _).trans (add_le_add b (he t))
  exact (pow_le_pow_left₀ (norm_nonneg _) d 2).trans_eq (by ring)

private theorem error_norm (k t s : ℝ) (v w : Weighted) :
    ‖s⁻¹ • (rotate (k*(t+s)) v - rotate (k*t) v) -
        (-Complex.I) • rotate (k*t) w‖^2 = ∫ z, ‖diff k t v w s z‖^2 ∂μ := by
  rw [norm_weighted]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (s⁻¹ • (rotate (k*(t+s)) v - rotate (k*t) v))
      ((-Complex.I) • rotate (k*t) w),
    Lp.coeFn_smul (s⁻¹) (rotate (k*(t+s)) v - rotate (k*t) v),
    Lp.coeFn_smul (-Complex.I) (rotate (k*t) w),Lp.coeFn_sub (rotate (k*(t+s)) v) (rotate (k*t) v),
    rotate_ae (k*(t+s)) v,rotate_ae (k*t) v,rotate_ae (k*t) w] with z h a b c d e f
  simp only [h,Pi.sub_apply,a,Pi.smul_apply,b,c,d,e,f,smul_eq_mul,diff]

private theorem error_limit (t : ℝ) (h : Energy k v w) :
    Tendsto (fun s => ∫ z, ‖diff k t v w s z‖^2 ∂μ) (𝓝[≠] 0) (𝓝 0) := by
  have hi : Integrable (fun z => ‖w z‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp w).1).mp (Lp.memLp w)
  have e : (0:ℝ) = ∫ _x : ℝ, (0:ℝ) ∂μ := by simp
  conv_rhs => rw [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => 4*‖w z‖^2)
    (Eventually.of_forall fun s => ?_) ?_ (hi.const_mul 4) ?_
  · have hphase (a : ℝ) : Continuous (phase a) := by unfold phase; fun_prop
    have hm : AEStronglyMeasurable (diff k t v w s) μ :=
      (((hphase _).aestronglyMeasurable.mul (Lp.memLp v).1).sub
        ((hphase _).aestronglyMeasurable.mul (Lp.memLp v).1) |>.const_smul s⁻¹).sub
      (aestronglyMeasurable_const.mul ((hphase _).aestronglyMeasurable.mul (Lp.memLp w).1))
    exact hm.norm.pow 2
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [h] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact diff_bound t z hz hs
  · filter_upwards [h] with z hz
    have hd : Tendsto (fun s => diff k t v w s z) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [diff,sub_self] using
        (hasDerivAt_iff_tendsto_slope_zero.mp (point_derivative t z hz)).sub_const
          (-Complex.I * (phase (k*t) z * w z))
    simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0)] using hd.norm.pow 2

theorem strong_derivative (h : Energy k v w) (t : ℝ) :
    HasDerivAt (fun s => rotate (k*s) v) ((-Complex.I) • rotate (k*t) w) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have e := (error_limit t h).sqrt
  simp only [← error_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at e
  simpa only [dist_eq_norm] using e

theorem rotate_continuous (v : Weighted) : Continuous (fun s => rotate s v) := by
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp (WJ_dense v)
  have h : TendstoUniformly (fun n s => rotate s (a n)) (fun s => rotate s v) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
    filter_upwards [Metric.tendsto_nhds.mp ht ε he] with n hn s
    rwa [(rotate s).isometry.dist_eq,dist_comm]
  apply h.continuous
  refine Eventually.of_forall fun n => ?_
  obtain ⟨p,hp⟩ := ha n
  rw [← hp,continuous_iff_continuousAt]
  intro t
  simpa only [one_mul] using (strong_derivative (energy_poly 1 p) t).continuousAt

theorem ray_continuous : Continuous ray := rotate_continuous (WJ 1)

theorem ray_schrodinger (k t : ℝ) :
    ∃ w : Weighted, Energy k (ray (k*t)) w ∧
      HasDerivAt (fun s => ray (k*s)) ((-Complex.I) • w) t :=
  ⟨_,(energy_poly k 1).rotate (k*t),strong_derivative (energy_poly k 1) t⟩

#print axioms strong_derivative
#print axioms rotate_continuous
#print axioms ray_schrodinger
end ADM.Quantum.GravJoint.Conditional

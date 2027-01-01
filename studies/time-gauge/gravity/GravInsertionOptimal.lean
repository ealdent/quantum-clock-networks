import GravInsertionSection
import GravInsertionPairing

/-! # Exact optimal cost and strong pointwise convergence of the empirical readings -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
open Weight
open HalfFock (P)
open HalfFock.Variance (poly moment)
open HalfFock.Insertion (cost probeSum probeSum_poly diagonal diagonal_nonneg)
open HalfFock.Insertion (average average_poly average_square square_norm)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

variable (u : Interaction) (r : Critical u)

def squarePacket (b : Test u) := packet u r (OrderTest.square b)

theorem integrated_formula {n : ℕ} (hn : n ≠ 0) (p : Bivariate) :
    budget u r (empirical u n p) = (n:ℝ)⁻¹ * budget u r (canonical u p) +
      (1-(n:ℝ)⁻¹) * ‖J p‖^2 := by
  let z : ℂ := ((n:ℝ)⁻¹ : ℝ)
  have h : ⟪J 1,squarePacket u r (empirical u n p)⟫_ℂ =
      z * ⟪J 1,squarePacket u r (canonical u p)⟫_ℂ +
      (1-z)*⟪packet u r (canonical u p),packet u r (canonical u p)⟫_ℂ := by
    apply joint_integral
    filter_upwards [J_eval 1,packet_gaussian u r (OrderTest.square (empirical u n p)),
      packet_gaussian u r (OrderTest.square (canonical u p)),
      packet_gaussian u r (canonical u p)] with t a b c d
    filter_upwards [a,b,c,d] with w e f g j
    simp only [e,eval_one,map_one,one_mul,squarePacket,f,g,j,z,Complex.ofReal_inv,
      Complex.ofReal_natCast]
    exact budget_formula u r hn p w (Real.sqrt t)
  rw [packet_canonical] at h
  change (⟪J 1,squarePacket u r (empirical u n p)⟫_ℂ).re = _
  rw [h,Complex.add_re,Complex.mul_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,
    Complex.one_im,Complex.one_re,show z.re = (n:ℝ)⁻¹ from rfl,show z.im = 0 from rfl,
    zero_mul,zero_sub,neg_zero,zero_mul,sub_zero,sub_zero]
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

theorem uniform_estimate {n : ℕ} (hn : n ≠ 0) (p : Bivariate) (b : Test u) :
    ‖packet u r (multiply u (empirical u n p) b) - J (p * universal u r b)‖^2 ≤
      (n:ℝ)⁻¹ * (⟪squarePacket u r (canonical u p),squarePacket u r b⟫_ℂ).re := by
  apply joint_bound
  let v := packet u r (multiply u (empirical u n p) b)
  let y := J (p * universal u r b)
  filter_upwards [Lp.coeFn_sub v y,packet_gaussian u r (multiply u (empirical u n p) b),
    J_eval (p * universal u r b),packet_gaussian u r (OrderTest.square (canonical u p)),
    packet_gaussian u r (OrderTest.square b),HalfFock.Dilation.law_pos] with t d h e j k ht
  rw [d,Pi.sub_apply]
  filter_upwards [Lp.coeFn_sub (v t) (y t),h,e,j,k] with w a c f g h'
  change ‖(v t - y t) w‖^2 ≤ _ ∧ _
  rw [a,Pi.sub_apply]
  simp only [v,y,squarePacket,c,f,g,h']
  refine ⟨?_,gaussian_sq_real u r _ _ _⟩
  rw [gaussian_sq,gaussian_sq,surface_canonical,eval_mul,eval_mul,universal_eval,physical_at,
    HalfFock.Variance.poly_sqrt _ ht.le]
  change ‖moment (Real.sqrt t) (surface u r w (OrderTest.times (empirical u n p) b)) - _‖^2 ≤ _
  rw [surface_mul,surface_empirical]
  have k := HalfFock.Insertion.uniform (Real.sqrt t) (p.eval (C (w:ℂ))) hn (surface u r w b)
  rwa [← Complex.ofReal_pow,Real.sq_sqrt ht.le] at k

theorem empirical_limit (p : Bivariate) (b : Test u) :
    Tendsto (fun n => packet u r (multiply u (empirical u n p) b)) atTop
      (𝓝 (J (p * universal u r b))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let K := (⟪squarePacket u r (canonical u p),squarePacket u r b⟫_ℂ).re
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * K) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const K
  have d : Tendsto (fun n : ℕ =>
      ‖packet u r (multiply u (empirical u n p) b) - J (p * universal u r b)‖^2)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ h
    filter_upwards [eventually_gt_atTop 0] with n hn using uniform_estimate u r hn.ne' p b
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using d.sqrt

theorem optimal (p : Bivariate) :
    Tendsto (fun n => budget u r (empirical u n p)) atTop (𝓝 (‖J p‖^2)) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have k := (h.mul_const (budget u r (canonical u p))).add
    ((tendsto_const_nhds (x:=(1:ℝ)) |>.sub h).mul_const (‖J p‖^2))
  rw [zero_mul,sub_zero,one_mul,zero_add] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using (integrated_formula u r hn.ne' p).symm
#print axioms integrated_formula
#print axioms uniform_estimate
#print axioms empirical_limit
#print axioms optimal
end ADM.Quantum.GravJoint.Local

import TorusMotionGaugeKinetic

/-! # A uniform first- and second-derivative estimate for the frozen potential -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin kin_scale_left kin_scale_right kin_add_left kin_add_right
  div_add div_scale pair_rate rate_pair)
open TorusStaticKin (lap hess correction reduce inverse_constant correction_div correction_null
  correction_sym correction_trace correction_pair kin_swap reduce_trace)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {z : Q} {B A : Tensor R} {f : R}


open TorusAtlas.Complementary (lap_apply lap_d)
open LatticeGauge (parts)

theorem gauge_poincare (hf : avg f = 0) : L f ≤ W (grad chart f) := by
  apply le_of_sq_le_sq _ (W_nonneg _)
  rw [L_sq,W_sq]
  refine (TorusInterpolation.poincare hf).trans_eq ?_
  simp only [lap_apply,Finset.mul_sum,map_sum,parts,Finset.sum_neg_distrib,neg_neg,dot,grad]

theorem gauge_flat_lap (f : R) : lap delta f = TorusAtlas.Complementary.lap f := by
  rw [lap,pair_delta]
  rfl

theorem gauge_flat_hessian (f : R) : M (hess f) = L (lap delta f) := by
  have he := TorusInterpolation.gradient_energy (grad chart f)
  have hb : M (hess f)^2 = L (lap delta f)^2 := by
    rw [M_sq,L_sq,gauge_flat_lap]
    refine he.trans ?_
    simp only [grad,lap_d,parts,neg_neg]
    rw [← map_sum,← Finset.sum_mul]
    rfl
  exact (sq_eq_sq₀ (M_nonneg _) (L_nonneg _)).mp hb

theorem gauge_hessian (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (f : R) :
    M (hess f) ≤ 2 * L (lap (g z).b f) := by
  have h := gauge_pair_cap (gauge_inverse hb) (hess f)
  have e : lap delta f = lap (g z).b f - pair ((g z).b - delta) (hess f) := by
    rw [lap,lap,sub_pair]
    abel
  have t := gauge_L_sub (lap (g z).b f) (pair ((g z).b - delta) (hess f))
  rw [← e,← gauge_flat_hessian] at t
  linarith only [h,t,M_nonneg (hess f)]

private theorem lap_parts {A : Tensor R} (h : ∀ i j k, chart.d k (A i j) = 0) (f : R) :
    avg (f * lap A f) = -∑ i, ∑ j, avg ((A i j * chart.d i f) * chart.d j f) := by
  simp only [lap,pair,hess,jac,grad,Finset.mul_sum,map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,parts,Derivation.leibniz,h,smul_eq_mul,smul_eq_mul,mul_zero,zero_add]

theorem gauge_gradient (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (f : R) :
    W (grad chart f)^2 ≤ -2 * avg (f * lap (g z).b f) := by
  let v := grad chart f
  let A := (g z).b - delta
  have hA : ∀ i j k, chart.d k (A i j) = 0 := by
    intro i j k
    simp [A,inverse_constant z hq,delta,apply_ite]
  have hc (i j : I) : |avg ((A i j * v i) * v j)| ≤
      (1/64000:ℝ) * W v ^ 2 := by
    refine (L_cs _ _).trans ?_
    rw [sq,← mul_assoc]
    refine mul_le_mul ?_ (L_vec v j) (L_nonneg _) (by have := W_nonneg v; positivity)
    exact (L_mul (f:=A i j) (fun x => gauge_inverse hb x i j) _).trans
      (mul_le_mul_of_nonneg_left (L_vec v i) (by norm_num))
  have h : |avg (f * lap A f)| ≤ 3*(3*((1/64000:ℝ)*W v ^ 2)) := by
    rw [lap_parts hA,abs_neg]
    exact TorusLapse.cap_sum fun i => TorusLapse.cap_sum fun j => hc i j
  have he : avg (f * lap delta f) = - W v^2 := by
    rw [gauge_flat_lap,W_sq]
    simp only [lap_apply,Finset.mul_sum,map_sum,parts,Finset.sum_neg_distrib,dot,v,grad]
  have hsub : lap A f = lap (g z).b f - lap delta f := sub_pair _ _ _
  rw [hsub,mul_sub,map_sub,he] at h
  change W v^2 ≤ _
  linarith only [(abs_le.mp h).2,sq_nonneg (W v)]

#print axioms gauge_poincare
#print axioms gauge_flat_hessian
#print axioms gauge_hessian
#print axioms gauge_gradient
end ADM.Quantum.Motion

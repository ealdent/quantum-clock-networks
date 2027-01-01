import TorusMotionGaugeTest
import TorusMotionGaugeGradient

/-! # Vary the homogeneous metric while keeping the same scalar corrector

The error tolerance is used only at the base point. -/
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


variable {z' : Q} {B' : Tensor R} {η n : ℝ}

theorem gauge_lap_bound (he : L (pair (g z).q (reduce (g z).b B f) -
    avg (pair (g z).q B) • (1:R)) ≤ η) :
    L (lap (g z).b f) ≤ L (pair (g z).q B) + η := by
  let t := pair (g z).q B
  have hl : L (LatticeExact.center t) ≤ L t := by
    apply le_of_sq_le_sq _ (L_nonneg _)
    have hs := TorusStaticKin.residual_identity (0:R) t
    have sn (x : R) : (-x)^2 = x^2 := by ring
    rw [zero_sub,zero_sub,sn,sn,map_neg,map_zero] at hs
    rw [L_sq,L_sq,← pow_two,← pow_two]
    linarith only [hs,sq_nonneg (avg t)]
  let e := pair (g z).q (reduce (g z).b B f) - avg t • (1:R)
  have hd : LatticeExact.center t - e = lap (g z).b f := by
    unfold LatticeExact.center e t
    rw [reduce_trace]
    abel
  rw [← hd]
  exact (gauge_L_sub _ _).trans (add_le_add hl he)

theorem gauge_hessian_bound (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (he : L (pair (g z).q (reduce (g z).b B f) - avg (pair (g z).q B) • (1:R)) ≤ η) :
    M (hess f) ≤ 2 * (L (pair (g z).q B) + η) :=
  (gauge_hessian hb f).trans (mul_le_mul_of_nonneg_left (gauge_lap_bound he) (by norm_num))

theorem gaugeCross_sub_left (S T A F : Tensor R) :
    gaugeCross (S-T) A F = gaugeCross S A F - gaugeCross T A F := by
  funext i j
  simp only [gaugeCross,pair_sub,sub_mul,Pi.sub_apply,Finset.sum_sub_distrib]
  abel

theorem gaugeCross_sub_right (A S T F : Tensor R) :
    gaugeCross A (S-T) F = gaugeCross A S F - gaugeCross A T F := by
  funext i j
  simp only [gaugeCross,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,mul_sub]
  abel

theorem gauge_change (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hb' : ∀ x, Cap x ((g z').q - delta) (1/256000))
    (hd : ∀ x, Cap x ((g z').b - (g z).b) n) (f : R) :
    M (gaugePart z' f - gaugePart z f) ≤ 324*n*M (hess f) := by
  let S := (g z').b
  let T := (g z).b
  have hs : ∀ x, Cap x S 2 := gauge_entry (m:=1/64000) (by norm_num) (gauge_inverse hb')
  have ht : ∀ x, Cap x T 2 := gauge_entry (m:=1/64000) (by norm_num) (gauge_inverse hb)
  have he : correction S f - correction T f =
      gaugeCross (S-T) S (hess f) + gaugeCross T (S-T) (hess f) := by
    rw [gaugeCross_sub_left,gaugeCross_sub_right,sub_add_sub_cancel,
      gaugeCross_self,gaugeCross_self,gaugeAdj,gaugeAdj,pair_comm (hess f) S,
      pair_comm (hess f) T]
    rfl
  have hv : gaugePart z' f - gaugePart z f = (1/2:ℝ) • (correction S f - correction T f) := by
    funext i j
    simp only [gaugePart,S,T,Pi.sub_apply,Pi.smul_apply,smul_sub]
  rw [hv,he,M_smul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := (M_add _ _).trans
    (add_le_add (gaugeCross_bound hd hs (hess f)) (gaugeCross_bound ht hd (hess f)))
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  ring

theorem gauge_reduce_change (hb : ∀ x, Cap x ((g z).q - delta) (1/256000))
    (hb' : ∀ x, Cap x ((g z').q - delta) (1/256000))
    (hd : ∀ x, Cap x ((g z').b - (g z).b) n) (B B' : Tensor R) (f : R) :
    M (reduce (g z').b B' f - reduce (g z).b B f) ≤
      M (B' - B) + 324*n*M (hess f) := by
  have h := M_add (B' - B) ((-1:ℝ) • (gaugePart z' f - gaugePart z f))
  have hn (D : Tensor R) : (-1:ℝ) • D = -D := by
    funext i j
    simp only [Pi.smul_apply,Pi.neg_apply,neg_one_smul]
  rw [M_smul,abs_neg,abs_one,one_mul,hn] at h
  have he : reduce (g z').b B' f - reduce (g z).b B f =
      B'-B + -(gaugePart z' f - gaugePart z f) := by
    rw [eq_sub_of_add_eq (gauge_split z' B' f),
        eq_sub_of_add_eq (gauge_split z B f)]
    abel
  rw [he]
  exact h.trans (add_le_add le_rfl (gauge_change hb hb' hd f))

#print axioms gauge_hessian_bound
#print axioms gauge_change
#print axioms gauge_reduce_change
end ADM.Quantum.Motion

import GowdyVolumeUVRowHamiltonian

/-! # Free homogeneous momentum on the signed-scale radiation space

The scalar phase is applied fibrewise. The value assigned at zero scale
does not affect the Hilbert vector. -/

noncomputable section
namespace ADM.Gowdy.VolumeUV.ZeroMode
open Weyl (phase phase_cont phase_zero phase_add)
open MeasureTheory VolumeUVDirect
open scoped Topology
set_option maxHeartbeats 850000

def rate (p k : ℝ) : ℝ := 2*Real.pi*p^2/k

private def fibre (p t k : ℝ) : Product.Op Radiation :=
  phased (-(rate p k)*t) (LinearIsometryEquiv.refl ℂ Radiation)

private theorem regular (p t : ℝ) : VolumeUVDirect.Regular (fibre p t) := by
  intro k hk y
  have hr : ContinuousAt (rate p) k := continuousAt_const.div continuousAt_id hk
  exact (phase_cont.continuousAt.comp (hr.neg.mul continuousAt_const)).smul continuousAt_const

def free (p t : ℝ) : Product.Op State := direct (fibre p t) (regular p t)

theorem free_ae (p t : ℝ) (x : State) :
    ∀ᵐ k : ℝ, free p t x k = phase (-(rate p k)*t) • x k :=
  direct_ae (regular p t) x

theorem free_zero (p : ℝ) (x : State) : free p 0 x = x := by
  apply Lp.ext
  filter_upwards [free_ae p 0 x] with k h
  rw [h,mul_zero,phase_zero,one_smul]

theorem free_comp (p t u : ℝ) (x : State) : free p t (free p u x) = free p (t+u) x := by
  apply Lp.ext
  filter_upwards [free_ae p t (free p u x),free_ae p u x,free_ae p (t+u) x] with k h g l
  rw [h,g,l,smul_smul,← phase_add,mul_add]

theorem free_joint :
    Continuous (fun q : (ℝ × ℝ) × State => free q.1.1 q.1.2 q.2) := by
  refine VolumeUVDirect.direct_joint (U := fun p : ℝ × ℝ => fibre p.1 p.2)
    (fun p => regular p.1 p.2) ?_
  intro k _ y
  have hr : Continuous (fun p : ℝ × ℝ => -(rate p.1 k)*p.2) := by
    unfold rate
    fun_prop
  exact (phase_cont.comp hr).smul continuous_const

theorem free_inFrame (p t : ℝ) (r : ℝ → ℝ) (a b : ℝ) (x : State) :
    free p t (inFrame r a b x) = inFrame r a b (free p t x) := by
  apply Lp.ext
  filter_upwards [free_ae p t (inFrame r a b x),inFrame_ae r a b (free p t x),
    inFrame_ae r a b x,free_ae p t x] with k h g j l
  rw [h,g,j,l,map_smul,smul_comm]

theorem free_flow (p t : ℝ) (r : ℝ → ℝ) (a b : ℝ) (x : State) :
    free p t (flow r a b x) = flow r a b (free p t x) := by
  apply Lp.ext
  filter_upwards [free_ae p t (flow r a b x),flow_ae r a b (free p t x),
    flow_ae r a b x,free_ae p t x] with k h g j l
  rw [h,g,j,l,map_smul,smul_comm]

theorem rate_le {p k P d : ℝ} (hd : 0 < d) (hp : |p| ≤ P) (hk : d ≤ |k|) :
    |rate p k| ≤ 2*Real.pi*P^2/d := by
  rw [rate,abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*p^2)]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (sq_le_sq' (abs_le.mp hp).1 (abs_le.mp hp).2) (by positivity)) hd hk

theorem free_le {p t P d : ℝ} (hd : 0 < d) (hp : |p| ≤ P) {x : State}
    (hx : ∀ᵐ k : ℝ, |k| < d → x k = 0) :
    ‖free p t x - x‖ ≤ (2*Real.pi*P^2/d) * |t| * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (free p t x) x,free_ae p t x,hx] with k h g h₀
  rw [h,Pi.sub_apply,g]
  by_cases hk : |k| < d
  · simp [h₀ hk]
  rw [show phase (-(rate p k)*t) • x k - x k =
      (phase (-(rate p k)*t) - 1) • x k by rw [sub_smul,one_smul],norm_smul]
  have he := VolumePhase.phase_lipschitz (-(rate p k)*t) 0
  rw [phase_zero,sub_zero,abs_mul,abs_neg] at he
  exact mul_le_mul_of_nonneg_right (he.trans
    (mul_le_mul_of_nonneg_right (rate_le hd hp (le_of_not_gt hk)) (abs_nonneg _))) (norm_nonneg _)

#print axioms rate
#print axioms free
#print axioms free_ae
#print axioms free_zero
#print axioms free_comp
#print axioms free_joint
#print axioms free_inFrame
#print axioms free_flow
#print axioms rate_le
#print axioms free_le

end ADM.Gowdy.VolumeUV.ZeroMode

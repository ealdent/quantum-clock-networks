import ModularTime.AreaEarlyDynamics
import ModularTime.AreaMatrixRoot

/-! Pull the universal profile back to arbitrary mode frequency 1/h.
Two real covariance solutions conserve their polarized determinant. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Filter Topology Cov WKB
set_option maxHeartbeats 1200000

variable {h z : ℝ}

theorem rescale_q (h z : ℝ) : q 1 (z/h) = q h z := by
  rw [q,q,div_div_eq_mul_div,one_mul]

def transportedAt (hh : 0 < h) : Moments h where
  P z := posPower (z/h)
  R z := crossPower (z/h)
  Q z := momPower (z/h)
  hp := hh
  pos _ _ := power_pos _
  heis _ hz := transported.heis _ (div_pos hz hh)
  dp z hz := by
    simpa only [mul_one_div] using
      (position_deriv (div_pos hz hh)).comp z ((hasDerivAt_id' z).div_const h)
  dr z hz := by
    simpa only [mul_one_div,rescale_q] using
      (cross_deriv_at (div_pos hz hh)).comp z ((hasDerivAt_id' z).div_const h)
  dq z hz := by
    simpa only [mul_one_div,rescale_q] using
      (momentum_deriv (div_pos hz hh)).comp z ((hasDerivAt_id' z).div_const h)

def orbit (hh : 0 < h) (z : ℝ) := moment (transportedAt hh) z

theorem orbit_ground (hh : 0 < h) (hz : 0 < z) : (orbit hh z).ground :=
  transported_ground (div_pos hz hh)

theorem pair_deriv (m n : Moments h) (hz : 0 < z) :
    HasDerivAt (fun x => (moment m x).form (moment n x)) 0 z := by
  convert ((((m.dq z hz).mul (n.dp z hz)).add ((m.dp z hz).mul (n.dq z hz))).sub
    (((m.dr z hz).const_mul 2).mul (n.dr z hz))) using 1
  ring

theorem pair_conserved (m n : Moments h) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (moment m s).loss (moment n s) = (moment m t).loss (moment n t) := by
  let f := fun u => (moment m (exp u)).form (moment n (exp u))
  have hd (u : ℝ) : HasDerivAt f 0 u := by
    simpa only [zero_mul] using (pair_deriv m n (exp_pos u)).comp u (hasDerivAt_exp u)
  have he := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) (log s) (log t)
  unfold f at he
  rw [exp_log hs,exp_log ht] at he
  exact congrArg (fun a => a-2) he

theorem zero_loss_physical {A V : Cov} (ha : A.ground) (hv : V.phys)
    (he : A.loss V = 0) : A = V := by
  have h := trace_identity A V
  have hf : A.form V = 2 := sub_eq_zero.mp he
  rw [hf,ha.2] at h
  have hd : V.det ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pow_pos ha.1 2)
    nlinarith only [h,sq_nonneg (V.P-A.P),sq_nonneg (A.R*V.P-V.R*A.P)]
  exact loss_zero ha ⟨hv.1,le_antisymm hd hv.2⟩ he

end ModularTime.Gowdy.Early

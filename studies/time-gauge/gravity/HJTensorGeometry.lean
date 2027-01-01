import HJModes
import HJPairHessian

/-!
# Linearized Ricci tensor on transverse, trace-free modes

At the flat background the first-order connection is the Christoffel
formula of the metric perturbation. Its trace vanishes by trace
freeness. Transversality removes the two mixed second derivatives.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

theorem origin_inverse : (g (flat 0)).b = delta := by
  have e := (g (flat 0)).inverse
  rwa [flat_q, act_delta] at e

theorem origin_volume : (g (flat 0)).v = 1 := by
  apply eval_ext
  intro x
  change Real.sqrt (eval x (det (delta : Tensor R))) = eval x 1
  simp [det, delta]

theorem origin_connection : (g (flat 0)).G = 0 := by
  change levi chart delta (g (flat 0)).b = 0
  funext i j k
  simp [levi, firstKind, delta, apply_ite]

theorem origin_ricci : ricci chart (g (flat 0)).G = 0 := by
  rw [origin_connection]
  funext i j
  simp [ricci, jac, dT, trace, diag, slice, zero_act, Finset.sum_apply]

variable {h : Tensor R}

theorem kernel_traceless (ht : pair delta h = 0) :
    (kernel 1).A (flat 0) (pack (h,0)) = pack (h,0) := by
  have hw := (g (flat 0)).volume
  rw [origin_volume, one_mul] at hw
  rw [kernel_A, unpack_pack, Symbol.A_eq]
  simp only [Symbol.K, flat_q, delta_both, ht, mul_zero, zero_smul, sub_zero,
    hw, one_mul, one_smul]

private theorem linear_connection (hs : Sym h) (k i j : I) :
    (g (flat 0)).change h k i j = firstKind chart h k i j := by
  have e := (g (flat 0)).lower_first_change hs k i j
  simp only [flat_q, delta_both, origin_connection, Pi.zero_apply, mul_zero, zero_add] at e
  simpa [delta] using e.symm

private theorem linear_trace (hs : Sym h) (ht : pair delta h = 0) :
    trace ((g (flat 0)).change h) = 0 := by
  funext i
  have e := (g (flat 0)).change_trace hs i
  rw [flat_q, ht, map_zero] at e
  have a := congrArg (half R * ·) e
  dsimp only at a
  rw [← mul_assoc, mul_comm (half R), two_half, one_mul, mul_zero] at a
  exact a

private theorem div_deriv (hd : divT chart h = 0) (i j : I) :
    ∑ k, chart.d k (chart.d i (h k j)) = 0 := by
  have e : ∑ k, chart.d k (h k j) = 0 := congrFun hd j
  calc
    _ = ∑ k, chart.d i (chart.d k (h k j)) :=
      Finset.sum_congr rfl fun k _ => chart.commute k i _
    _ = 0 := by rw [← map_sum, e, map_zero]

/-- The actual derivative of Ricci on the two transverse polarizations
is minus one half the componentwise flat Laplacian. -/
theorem ricci_transverse (hs : Sym h) (ht : pair delta h = 0) (hd : divT chart h = 0)
    (i j : I) :
    ricciChange chart (g (flat 0)).G ((g (flat 0)).change h) i j =
      half R * (-(∑ k, chart.d k (chart.d k (h i j)))) := by
  have hz : ∀ k, slice (0 : Connection R) k = 0 := fun _ => rfl
  have hzt : transpose (0 : Tensor R) = 0 := rfl
  have hztr : trace (0 : Connection R) = 0 := by funext k; simp [trace, diag, slice]
  rw [ricciChange, linear_trace hs ht, origin_connection]
  simp only [component, hz, hztr, hzt, Pi.zero_apply, zero_smul, smul_zero,
    act_zero, zero_act, add_zero, sub_zero, Pi.sub_apply, jac, map_zero, Finset.sum_apply, dT,
    linear_connection hs, firstKind, Derivation.leibniz, d_half, smul_eq_mul, mul_zero, map_sub,
    map_add, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    div_deriv hd, zero_sub]

/-- No Fourier restriction is used until an eigenvalue is supplied. -/
theorem ricci_eigen (hs : Sym h) (ht : pair delta h = 0) (hd : divT chart h = 0)
    {a : ℝ} (he : ∀ i j, ∑ k, chart.d k (chart.d k (h i j)) = -a • h i j) :
    ricciChange chart (g (flat 0)).G ((g (flat 0)).change h) = (a/2) • h := by
  funext i j
  rw [ricci_transverse hs ht hd, he, neg_smul, neg_neg, Pi.smul_apply, Pi.smul_apply]
  apply eval_ext
  intro x
  rw [map_mul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    show eval x (half R) = (1 / 2 : ℝ) from rfl]
  ring

#print axioms kernel_traceless
#print axioms ricci_transverse
#print axioms ricci_eigen
end ADM.Quantum.HJ

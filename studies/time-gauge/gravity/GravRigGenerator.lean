import GravRigFlow

/-! # Identification of the added generator on actual ADM packets -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rig
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae weight amp amp_pos law_integrable law_integral)
open Conditional
open Gowdy.History
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2360

open HalfFock.Dilation (corrected evolution evolution_zero scaled_derivative)
open ProfileScale (coefficient)
open GravStationary (Test theta conjugate lift)
variable (u : Interaction) (r : Stationary.Critical u) (k : ℝ)

def constraint : Module.End ℂ (Test u) := conjugate u r + (k:ℂ) • theta u

theorem constraint_apply (p : Test u) :
    constraint u r k p = conjugate u r p + (k:ℂ) • theta u p := rfl

/-- Parameter s gives the convention exp(i s (A+kθ)), while a = −3s/2
is the translation parameter used for Lebesgue group averaging. -/
def flow (k s : ℝ) := action k (-(3/2)*s)

theorem flow_tensor (s : ℝ) (v z : Weighted) :
    flow k s (tensor v z) = tensor (evolution ((3/2)*s) v) (rotate (-k*s) z) := by
  apply Lp.ext
  filter_upwards [action_formula k (-(3/2)*s) (tensor v z),
    tensor_ae (evolution ((3/2)*s) v) (rotate (-k*s) z),
    tensor_ae (evolution ((3/2)*s) v) z] with t h e d
  rw [show -(-(3/2)*s) = (3/2)*s by ring,
    show k * (-(3/2)*s/(3/2)) = -k*s by ring,← Rate.evolve,Rate.evolve_tensor,d,map_smul] at h
  exact h.trans e.symm

theorem theta_tensor (n : ℕ) (p : Stationary.Test u) :
    packet u r (theta u (lift u n p)) =
      tensor (WJ (Stationary.physical u r p)) (WJ (X * X^n)) := by
  have a : Rate.thetaGraph (packet u r (lift u n p))
      (tensor (WJ (Stationary.physical u r p)) (WJ (X * X^n))) := by
    rw [packet_lift]
    let q := WJ (Stationary.physical u r p)
    filter_upwards [tensor_ae q (WJ (X^n)),tensor_ae q (WJ (X * X^n))] with t e h
    rw [e,h]
    filter_upwards [Lp.coeFn_smul (q t) (WJ (X * X^n)),Lp.coeFn_smul (q t) (WJ (X^n)),
      WJ_ae (X*X^n),WJ_ae (X^n)] with z d f g b
    rw [d,f,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,g,b,
      eval_mul,eval_X,mul_left_comm]
  exact Rate.thetaGraph_unique (Rate.thetaGraph_packet _ _ _) a

private theorem flow_lift (n : ℕ) (p : Stationary.Test u) :
    HasDerivAt (fun s => flow k s (packet u r (lift u n p)))
      (Complex.I • packet u r (constraint u r k (lift u n p))) 0 := by
  let f := Stationary.physical u r p
  have hd : HasDerivAt (fun s => rotate (-k*s) (WJ (X^n)))
      ((Complex.I * k) • WJ (X * X^n)) 0 := by
    simpa only [mul_zero,rotate_zero,smul_smul,Complex.ofReal_neg,neg_mul_neg] using
      strong_derivative (energy_poly (-k) (X^n)) 0
  have he := Conditional.tensor_derivative (scaled_derivative (3/2) f) hd
  rw [mul_zero,evolution_zero,mul_zero,rotate_zero,tensor_smul_right,
    ← Complex.coe_smul,tensor_smul_left] at he
  have hc : Complex.I * coefficient = ((3/2:ℝ):ℂ) := by
    rw [coefficient,mul_left_comm,mul_neg,Complex.I_mul_I,neg_neg,mul_one]
  simp only [packet_lift,flow_tensor,constraint_apply,map_add,map_smul,Rate.packet_conjugate_lift,
    theta_tensor,tensor_smul_left,smul_add,smul_smul,hc]
  rw [add_comm]
  exact he

theorem packet_derivative (p : Test u) :
    HasDerivAt (fun s => flow k s (packet u r p))
      (Complex.I • packet u r (constraint u r k p)) 0 := by
  refine GravStationary.lift_induction u (fun q =>
    HasDerivAt (fun s => flow k s (packet u r q))
      (Complex.I • packet u r (constraint u r k q)) 0)
      (flow_lift u r k) ?_ ?_ p
  · intro a b ha hb
    simp only [map_add,smul_add]
    exact ha.add hb
  · intro z a ha
    simp only [map_smul]
    rw [smul_comm Complex.I z]
    exact ha.const_smul z

def factor : ℂ := ((-1/(3/2):ℝ):ℂ) * Complex.I

theorem factor_ne : factor ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)) Complex.I_ne_zero

theorem action_derivative (p : Test u) (a : ℝ) :
    HasDerivAt (fun b => action k b (packet u r p))
      (factor • action k a (packet u r (constraint u r k p))) a := by
  let f : ℝ → ℝ := fun b => (-1/(3/2))*(b-a)
  have ht : HasDerivAt f (-1/(3/2)) a := by
    simpa only [mul_one] using ((hasDerivAt_id' a).sub_const a).const_mul (-1/(3/2))
  have hf : f a = 0 := by simp [f]
  have hd := (packet_derivative u r k p).scomp_of_eq a ht hf.symm
  have g := ((action k a).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt a hd
  change HasDerivAt (fun b => action k a (flow k (f b) (packet u r p)))
    (action k a (((-1/(3/2):ℝ)) • Complex.I • packet u r (constraint u r k p))) a at g
  rw [← Complex.coe_smul,map_smul,map_smul,smul_smul] at g
  apply g.congr_of_eventuallyEq
  filter_upwards with b
  rw [flow,← action_add,show a + -(3/2)*f b = b by unfold f; ring]

#print axioms packet_derivative
#print axioms action_derivative
end ADM.Quantum.GravJoint.Rig

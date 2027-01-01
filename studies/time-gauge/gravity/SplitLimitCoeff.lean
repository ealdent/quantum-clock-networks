import SplitLimitBase
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
Real polynomial identities on arbitrary smooth probe parameters.
Directional differentiation also identifies the individual coefficients.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set MvPolynomial
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {σ : Type}

private theorem eval_deriv (p : MvPolynomial σ ℝ) (z : σ → ℝ) (i : σ) [DecidableEq σ] :
    HasDerivAt (fun t : ℝ => eval (fun j => z j + t * (if j = i then 1 else 0)) p)
      (eval z (pderiv i p)) 0 := by
  let f (t : ℝ) (j : σ) := z j + t * (if j = i then 1 else 0)
  change HasDerivAt (fun t => eval (f t) p) _ _
  have hz : f 0 = z := by funext j; simp [f]
  have ht (j : σ) : HasDerivAt (fun t => f t j) (if j = i then (1 : ℝ) else 0) 0 := by
    simpa only [f, id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0)).const_add (z j))
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, pderiv_C, map_zero]
    exact hasDerivAt_const _ _
  | add p q h k =>
    simp only [map_add]
    exact h.add k
  | mul_X p j h =>
    have he : eval z (pderiv i (X j)) = (if j = i then 1 else 0) := by
      by_cases hj : j = i
      · subst j
        rw [pderiv_X_self, map_one, if_pos rfl]
      · rw [pderiv_X_of_ne hj, map_zero, if_neg hj]
    simpa only [pderiv_mul, map_add, map_mul, eval_X, he, Pi.mul_apply, hz]
      using h.mul (ht j)

private theorem coeff_axis (p : MvPolynomial σ ℝ) (m : σ →₀ ℕ) (i : σ) :
    coeff m (pderiv i p) =
      ((m i + 1 : ℕ) : ℝ) * coeff (Finsupp.single i 1 + m) p := by
  classical
  rw [← coeff_X_mul m i]
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul]
    by_cases h : Finsupp.single i 1 + m = u
    · subst u
      simp [add_comm]
    · simp [coeff_monomial, Ne.symm h]
  | add p q hp hq =>
    rw [map_add, mul_add, coeff_add, hp, hq, coeff_add, mul_add]

private theorem zero_coeff (m : σ →₀ ℕ) (p : MvPolynomial σ ℝ)
    (h : ∀ᶠ z in 𝓝 (0 : σ → ℝ), eval z p = 0) : coeff m p = 0 := by
  classical
  have step (u : σ →₀ ℕ) (i : σ)
      (hu : ∀ q : MvPolynomial σ ℝ, (∀ᶠ z in 𝓝 (0 : σ → ℝ), eval z q = 0) → coeff u q = 0)
      (q : MvPolynomial σ ℝ) (hq : ∀ᶠ z in 𝓝 (0 : σ → ℝ), eval z q = 0) :
      coeff (Finsupp.single i 1 + u) q = 0 := by
    have hd : ∀ᶠ z in 𝓝 (0 : σ → ℝ), eval z (pderiv i q) = 0 := by
      filter_upwards [hq.eventually_nhds] with z hz
      have he := eval_deriv q z i
      let curve (t : ℝ) (j : σ) := z j + t * (if j = i then 1 else 0)
      have ht : Tendsto curve (𝓝 0) (𝓝 z) := by
        apply tendsto_pi_nhds.mpr
        intro j
        simpa only [curve, id_eq, zero_mul, add_zero] using
          (tendsto_const_nhds (x := z j)).add
            ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul_const (if j = i then (1 : ℝ) else 0))
      exact he.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (ht.eventually hz))
    have hc := hu (pderiv i q) hd
    rw [coeff_axis] at hc
    exact (mul_eq_zero.mp hc).resolve_left (by positivity)
  revert p
  induction m using Finsupp.induction with
  | zero =>
    intro p hp
    simpa only [eval_zero, constantCoeff_eq] using hp.self_of_nhds
  | @single_add i k m _ _ hm =>
    have hk : ∀ e : ℕ, ∀ q : MvPolynomial σ ℝ, (∀ᶠ z in 𝓝 (0 : σ → ℝ), eval z q = 0) →
        coeff (Finsupp.single i e + m) q = 0 := by
      intro e
      induction e with
      | zero => simpa using hm
      | succ e ih =>
        rw [add_comm e, Finsupp.single_add, add_assoc]
        exact step _ i ih
    exact hk k

/-- Values near zero on the real finite-dimensional probe family determine its
polynomial, including after any complex change of variables. -/
theorem real_poly_ext_near {p q : MvPolynomial σ ℝ}
    (h : ∀ᶠ z in 𝓝 (0 : σ → ℝ), eval z p = eval z q) :
    p = q := by
  apply sub_eq_zero.mp
  apply MvPolynomial.ext
  intro m
  rw [coeff_zero]
  refine zero_coeff m _ ?_
  filter_upwards [h] with z hz
  rw [map_sub, hz, sub_self]

theorem real_poly_ext {p q : MvPolynomial σ ℝ} (h : ∀ z : σ → ℝ, eval z p = eval z q) :
    p = q := real_poly_ext_near (Eventually.of_forall h)

#print axioms real_poly_ext_near
#print axioms real_poly_ext

end ADM.SplitLimit

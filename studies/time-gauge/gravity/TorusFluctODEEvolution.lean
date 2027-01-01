import TorusFluctODEExplicit

/-! # Verification of the exact evolution, including the turning point at zero shear -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter
open scoped Topology ComplexConjugate

theorem w_deriv (x : ℝ) :
    HasDerivAt w (Complex.I * (1 - w x) ^ 2) x := by
  have h := (hasDerivAt_id' x).ofReal_comp.const_mul Complex.I
  apply (h.div (h.const_add 1) (w_denom_ne x)).congr_deriv
  simp only [w, Complex.ofReal_one, mul_one]
  have hn := w_denom_ne x
  field_simp
  ring

private def p (n : ℕ) (x : ℝ) : ℂ := c n * w x ^ n

private theorem b_p (n : ℕ) (x : ℝ) :
    b n * p (n+1) x = ((n:ℂ) + 1/2) * w x * p n x := by
  have he := congrArg Complex.ofReal (b_mul_c_succ n)
  push_cast at he
  unfold p
  rw [← mul_assoc, he, pow_succ]
  ring

private theorem d_p (n : ℕ) (x : ℝ) :
    d n * p (n-1) x = (n:ℂ) * c n * w x ^ (n-1) := by
  have he := congrArg Complex.ofReal (d_mul_c_pred n)
  push_cast at he
  unfold p
  rw [← mul_assoc, he]

private theorem p_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (p n) (Complex.I * (-2 * (n:ℂ) * p n x + b n * p (n+1) x +
      d n * p (n-1) x - w x / 2 * p n x)) x := by
  apply (((w_deriv x).fun_pow n).const_mul (c n:ℂ)).congr_deriv
  rw [b_p, d_p]
  unfold p
  cases n with
  | zero => simp; ring
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

private def weight (x : ℝ) : ℂ := ((Real.sqrt (1 + x ^ 2))⁻¹ : ℝ)

private theorem weight_deriv (x : ℝ) :
    HasDerivAt weight (Complex.I * ((w x - conj (w x)) / 2) * weight x) x := by
  have hp : 0 < 1 + x ^ 2 := by positivity
  have hs := Real.sqrt_pos.mpr hp
  have hd : HasDerivAt (fun y : ℝ => (Real.sqrt (1 + y ^ 2))⁻¹)
      (-(x / (1 + x ^ 2)) * (Real.sqrt (1 + x ^ 2))⁻¹) x := by
    apply ((((hasDerivAt_id' x).fun_pow 2).const_add 1).sqrt hp.ne' |>.inv hs.ne').congr_deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Real.sq_sqrt hp.le]
    field_simp
  apply hd.ofReal_comp.congr_deriv
  rw [Complex.sub_conj, w_im, weight, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination -(((x / (1 + x ^ 2) : ℝ) : ℂ) * ↑((Real.sqrt (1 + x ^ 2))⁻¹ : ℝ)) *
    Complex.I_sq

private theorem solution_factor (a : ℝ) (n m : ℕ) (t : ℝ) :
    solution a n m t = conj (p n (elapsed a t)) * p m (elapsed a t) * weight (elapsed a t) := by
  simp only [solution, p, weight, map_mul, map_pow, Complex.conj_ofReal,
    Complex.ofReal_inv, div_eq_mul_inv]
  ring

private theorem conj_p_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => conj (p n y)) (-Complex.I *
      (-2 * (n:ℂ) * conj (p n x) + b n * conj (p (n+1) x) +
      d n * conj (p (n-1) x) - conj (w x) / 2 * conj (p n x))) x := by
  have hd := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (p_deriv n x)
  change HasDerivAt (fun y => conj (p n y)) (conj _) x at hd
  simpa only [map_mul, map_add, map_sub, map_div₀, map_neg, map_ofNat, Complex.conj_ofReal,
    Complex.conj_natCast, Complex.conj_I] using hd

set_option maxHeartbeats 800000 in
theorem solution_deriv (a : ℝ) (n m : ℕ) (t : ℝ) :
    HasDerivAt (solution a n m) (rhs a t (fun i j => solution a i j t) n m) t := by
  have he : solution a n m =
      (fun x => conj (p n x) * p m x * weight x) ∘ elapsed a :=
    funext (solution_factor a n m)
  have hd := (((conj_p_deriv n (elapsed a t)).fun_mul (p_deriv m (elapsed a t))).fun_mul
    (weight_deriv (elapsed a t))).scomp t (elapsed_deriv a t)
  rw [he]
  apply hd.congr_deriv
  simp only [Complex.real_smul, rhs, solution_factor]
  ring

#print axioms w_deriv
#print axioms solution_deriv

end ADM.Quantum.Osgood.Fluct

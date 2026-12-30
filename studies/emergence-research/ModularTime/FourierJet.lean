import ModularTime.StableDates

/-! The real part of a Fourier sum has no flat zero when a unique
active frequency has no partner at its negative. -/
namespace ModularTime.Squares
open Real Finset Set MeasureTheory Returns Unwrap Dates Comparison
open scoped ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I]

def jet (r : I → ℝ) (a : I → ℂ) (m : ℕ) (t : ℝ) :=
  (∑ j, a j * character r t j * rate (r j) ^ m).re

theorem jet_deriv (r : I → ℝ) (a : I → ℂ) (m : ℕ) (t : ℝ) :
    HasDerivAt (jet r a m) (jet r a (m+1) t) t := by
  apply Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.fun_sum (A := fun j x => a j * character r x j * rate (r j)^m) _)
  intro j _
  have z := (((((hasDerivAt_id' t).const_mul (r j)).const_mul (2*π)).ofReal_comp.mul_const
    Complex.I).cexp.const_mul (a j)).mul_const (rate (r j)^m)
  unfold character turn phase
  convert z using 1
  unfold rate
  push_cast
  rw [pow_succ]
  ring

theorem jet_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (r : I → ℝ) (c : P → I → ℂ) (h : ∀ i, ContDiff ℝ 1 (fun p => c p i)) (m : ℕ) :
    ContDiff ℝ 1 (fun z : P × ℝ => jet r (c z.1) m z.2) := by
  apply Complex.reCLM.contDiff.comp
    (ContDiff.sum (f := fun j (z : P × ℝ) => c z.1 j * character r z.2 j * rate (r j)^m) _)
  intro i _
  apply ContDiff.mul _ contDiff_const
  apply ((h i).comp contDiff_fst).mul
  unfold character turn phase
  simp only [← Complex.ofRealCLM_apply]
  fun_prop

theorem isolated (r : I → ℝ) (a : I → ℂ) (i : I)
    (nz : r i ≠ 0) (active : a i ≠ 0)
    (alone : ∀ j, a j ≠ 0 → r j = r i → j = i)
    (opp : ∀ j, a j ≠ 0 → -r j ≠ r i)
    (t : ℝ) (h : ∀ m, jet r a m t = 0) : False := by
  let v := fun j => a j * character r t j
  let b : I ⊕ I → ℂ := Sum.elim v (fun j => conj (v j))
  have e (m : ℕ) : ∑ j, b j * rate (both r j)^(m+1) = 0 := by
    have u := Complex.add_conj (∑ j, v j * rate (r j)^(m+1))
    have d : (∑ j, v j * rate (r j)^(m+1)).re = 0 := h _
    rw [d,mul_zero,Complex.ofReal_zero,map_sum] at u
    simpa [b,both,Fintype.sum_sum_type,rate,mul_neg,neg_mul,map_ofNat] using u
  have n : (2:ℂ)*π ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)
  have ve (j : I) (u : a j ≠ 0) : v j ≠ 0 := mul_ne_zero u (Complex.exp_ne_zero _)
  apply ve i active
  refine Dates.isolate (fun j => rate (both r j)) b e (Sum.inl i)
    (mul_ne_zero (mul_ne_zero n (Complex.ofReal_ne_zero.mpr nz)) Complex.I_ne_zero) ?_
  intro j u eq
  have f : both r j = r i := Complex.ofReal_injective
    (mul_left_cancel₀ n (mul_right_cancel₀ Complex.I_ne_zero eq))
  cases j with
  | inl j => exact congrArg Sum.inl (alone j (fun z => u (by simp [b,v,z])) f)
  | inr j => exact (opp j (fun z => u (by simp [b,v,z])) f).elim

end
end ModularTime.Squares

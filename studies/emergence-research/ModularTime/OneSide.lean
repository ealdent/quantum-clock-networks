import ModularTime.Shifted

/-! A real exponential sum with all its frequencies in one closed
half-line must be constant. Transfer the reality equation from
generic samples before isolating each nonzero frequency. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {n d : ℕ} {I : Type*} [Fintype I]

def rate (r : ℝ) : ℂ := 2*π*r*Complex.I

theorem one_coefficient (r : I → ℝ) (c : I → ℂ) (h : ∀ t, dot c (character r t) = 0)
    (i : I) (p : r i ≠ 0) (unique : ∀ j, r j = r i → j = i) :
    c i = 0 := by
  let f := fun (m : ℕ) (t : ℝ) => ∑ k, c k * character r t k * (rate (r k))^m
  have k (m : ℕ) (t : ℝ) : HasDerivAt (f m) (f (m+1) t) t := by
    apply HasDerivAt.fun_sum (A := fun i t => c i * character r t i * rate (r i)^m)
    intro j _
    have z := (((((hasDerivAt_id' t).const_mul (r j)).const_mul (2*π)).ofReal_comp.mul_const
      Complex.I).cexp.const_mul (c j)).mul_const (rate (r j)^m)
    unfold character turn phase
    convert z using 1
    unfold rate
    push_cast
    rw [pow_succ]
    ring
  have flat (m) (t) : f m t = 0 := by
    induction m generalizing t with
    | zero => simpa [f,dot_apply] using h t
    | succ m ih =>
      have e : f m = fun _ => 0 := funext ih
      exact (k m t).unique (by rw [e];exact hasDerivAt_const _ _)
  have v (m : ℕ) : ∑ j, c j * rate (r j) ^ (m+1) = 0 := by
    simpa [f,character,turn,phase] using flat (m+1) 0
  have nz : (2:ℂ)*π ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)
  refine Dates.isolate (fun j => rate (r j)) c v i
    (mul_ne_zero (mul_ne_zero nz (Complex.ofReal_ne_zero.mpr p)) Complex.I_ne_zero) ?_
  exact fun j _ e => unique j (Complex.ofReal_injective
    (mul_left_cancel₀ nz (mul_right_cancel₀ Complex.I_ne_zero e)))

def both (r : I → ℝ) : I ⊕ I → ℝ := Sum.elim r (fun i => -r i)
def reflect (a : I → ℂ) : I ⊕ I → ℂ := Sum.elim a (fun i => -conj (a i))

theorem doubled (r : I → ℝ) (a : I → ℂ) (t : ℝ) :
    dot (reflect a) (character (both r) t) =
      dot a (character r t) - conj (dot a (character r t)) := by
  simp only [dot_apply,Fintype.sum_sum_type,reflect,both,Sum.elim_inl,Sum.elim_inr,character,
    turn,neg_mul,mul_neg,phase_neg,map_sum,map_mul,sum_neg_distrib,sub_eq_add_neg]

theorem reality (r : I → ℝ) (simple : Function.Injective r)
    (side : ∀ i j, -r j = r i → r i = 0)
    (many : 2*Fintype.card I ≤ n) :
    ∀ᵐ T : Fin n → ℝ, ∀ a : I → ℂ, (∀ j, dot (reflect a) (character (both r) (T j)) = 0) →
    ∀ i, r i ≠ 0 → a i = 0 := by
  have le : Module.finrank ℂ (I ⊕ I → ℂ) ≤ n := by
    simpa [two_mul] using many
  filter_upwards [Stability.span_curve (analytic_character (both r)) le] with T q
  intro a p i h
  have e := q (dot (reflect a)).toLinearMap p
  refine one_coefficient (both r) (reflect a) e (Sum.inl i) h ?_
  rintro (j|j) eq
  · exact congrArg Sum.inl (simple eq)
  exact (h (side i j eq)).elim

end
end ModularTime.Comparison

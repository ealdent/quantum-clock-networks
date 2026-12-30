import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A differential form of the three-lines bound. All our functions
are finite sums of exponentials with real exponents. -/
namespace ModularTime.Mixed
open Filter Real Finset Complex.HadamardThreeLines
open scoped Topology
noncomputable section

theorem strip (f : ℂ → ℂ) (d : ℂ) (h : ℝ)
    (ana : Differentiable ℂ f) (bdd : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1))
    (one : f 0 = 1) (der : HasDerivAt f d 0)
    (l : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1) (r : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ exp h) :
    d.re ≤ h := by
  have top (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) : (f x).re ≤ exp (h*x) := by
    apply (Complex.re_le_norm _).trans
    have m : (x:ℂ) ∈ verticalClosedStrip 0 1 := ⟨x0,x1⟩
    have a := norm_le_interp_of_mem_verticalClosedStrip' (by norm_num : (0:ℝ)<1) m
      ana.diffContOnCl bdd (fun z hz => l z hz) (fun z hz => r z hz)
    simpa only [Real.one_rpow,one_mul,Complex.ofReal_re,sub_zero,div_one,exp_mul] using a
  have a := HasDerivAt.real_of_complex (z := (0:ℝ)) (by simpa using der :
    HasDerivAt f d ↑(0:ℝ))
  have b : HasDerivAt (fun x : ℝ => exp (h*x)) h 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul h).exp
  apply le_of_tendsto_of_tendsto a.tendsto_slope_zero_right b.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht hu
  have ht' : 0 < t := ht
  have hu' : t < 1 := hu
  simp only [smul_eq_mul,zero_add,Complex.ofReal_zero,one,Complex.one_re,mul_zero,exp_zero]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (top t ht'.le hu'.le) (le_refl 1))
    (inv_nonneg.mpr ht'.le)

def atom (b : ℝ) (z : ℂ) : ℂ := Complex.exp ((b:ℂ)*z)
theorem atom_norm (b : ℝ) (z : ℂ) : ‖atom b z‖ = exp (b*z.re) := by
  simp [atom,Complex.norm_exp]
theorem atom_zero (b : ℝ) : atom b 0 = 1 := by simp [atom]
theorem atom_add (b c : ℝ) (z : ℂ) : atom (b+c) z = atom b z * atom c z := by
  simp [atom,add_mul,Complex.exp_add]
theorem atom_der (a : ℂ) (b : ℝ) (z : ℂ) :
    HasDerivAt (fun z => a*atom b z) (a*(atom b z*b)) z := by
  simpa [atom] using (((hasDerivAt_id' z).const_mul (b:ℂ)).cexp.const_mul a)

variable {J : Type*} [Fintype J]

theorem exponential (a : J → ℂ) (b : J → ℝ) (h : ℝ)
    (one : ∑ j, a j = 1)
    (l : ∀ z : ℂ, z.re = 0 → ‖∑ j, a j * atom (b j) z‖ ≤ 1)
    (r : ∀ z : ℂ, z.re = 1 → ‖∑ j, a j * atom (b j) z‖ ≤ exp h) :
    (∑ j, a j * (b j:ℂ)).re ≤ h := by
  let f (z : ℂ) := ∑ j, a j * atom (b j) z
  have deriv (z : ℂ) : HasDerivAt f (∑ j, a j*(atom (b j) z*b j)) z :=
    HasDerivAt.fun_sum (fun j _ => atom_der _ _ _)
  refine strip f _ _ (fun z => (deriv z).differentiableAt) ?_
    (by simpa [f,atom_zero] using one) (by simpa [atom_zero] using deriv 0) l r
  refine ⟨∑ j, ‖a j‖*exp |b j|,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul,atom_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply exp_le_exp.mpr
  have u : z.re ∈ Set.Icc (0:ℝ) 1 := hz
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) u.1).trans
    (mul_le_of_le_one_right (abs_nonneg _) u.2)

end
end ModularTime.Mixed

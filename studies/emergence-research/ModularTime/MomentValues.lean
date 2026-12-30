import ModularTime.DampedMoments

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

def moment (z : ℂ) (n : ℕ) := ∫ x, term z n x ∂line

variable {z : ℂ} (hz : z.re = -1)
include hz

theorem step (n : ℕ) :
    z * moment z (n+1) = -(((n:ℂ)+1)*moment z n) := by
  let u := fun x : ℝ => (x:ℂ)^(n+1)
  let v := fun x : ℝ => Complex.exp (z*x)
  let du := fun x : ℝ => ((n:ℂ)+1)*(x:ℂ)^n
  let dv := fun x : ℝ => z*Complex.exp (z*x)
  have a (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : HasDerivAt u (du x) x := by
    simpa [u,du] using ((hasDerivAt_id' x).ofReal_comp.pow (n+1))
  have b (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) : HasDerivAt v (dv x) x := by
    simpa [v,dv,mul_comm] using ((hasDerivAt_id' x).ofReal_comp.const_mul z).cexp
  have l : u * dv = fun x => z * term z (n+1) x := by
    funext x
    simp [u,dv,term,mul_left_comm]
  have r : du * v = fun x => ((n:ℂ)+1) * term z n x := by
    funext x
    simp [du,v,term,mul_assoc]
  have i := integral_Ioi_mul_deriv_eq_deriv_mul a b
    (by rw [l]; exact (term_int hz _).const_mul _)
    (by rw [r]; exact (term_int hz _).const_mul _)
    (show Tendsto (u*v) (𝓝[>] 0) (𝓝 0) from first_term _)
    (show Tendsto (u*v) atTop (𝓝 0) from decay_term hz _)
  change (∫ x, (u*dv) x ∂line) = (0:ℂ) - 0 - ∫ x, (du*v) x ∂line at i
  rw [l,r,integral_const_mul,integral_const_mul,sub_zero,zero_sub] at i
  exact i

theorem values (n : ℕ) :
    moment z n = (n.factorial:ℂ) / (-z)^(n+1) := by
  have zn : z ≠ 0 := by intro b;simp [b] at hz
  induction n with
  | zero =>
    simp [moment,term,line,div_eq_mul_inv,integral_exp_mul_complex_Ioi (show z.re < 0 by rw [hz];norm_num)]
  | succ n ih =>
    apply mul_left_cancel₀ zn
    rw [step hz,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ _ (n+1)]
    field_simp

end ModularTime.RayModel
end

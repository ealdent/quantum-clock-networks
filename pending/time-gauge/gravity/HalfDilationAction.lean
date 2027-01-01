import HalfDilationWeight
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-! # Exact scaling as translation in log variance -/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open MeasureTheory Set Filter Polynomial
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 230000

theorem J_inj : Function.Injective J := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have he : raw p =ᵐ[volume] (fun _ => 0) := by
    refine (J_ae p).symm.trans ?_
    rw [hp]
    exact Lp.coeFn_zero _ _ _
  have hz : raw p = (fun _ => 0) :=
    (raw_continuous p).ae_eq_iff_eq volume continuous_const |>.mp he
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.Ioi_infinite (0:ℝ)).image Complex.ofReal_injective.injOn).mono
  rintro _ ⟨t,ht,rfl⟩
  have h := congrFun hz (Real.log t)
  change raw p (Real.log t) = 0 at h
  rw [raw,Real.exp_log ht] at h
  rw [Set.mem_setOf_eq,eval_zero]
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (amp_pos _ _).ne')

def U (s : ℝ) : H ≃ₗᵢ[ℂ] H := Gowdy.Weyl.W (-s) 0

theorem U_ae (s : ℝ) (x : H) : ⇑(U s x) =ᵐ[volume] fun u => x (u+s) := by
  refine (Gowdy.Weyl.W_ae (-s) 0 x).trans (Eventually.of_forall fun t => ?_)
  simp only [Gowdy.Weyl.action,zero_mul,Gowdy.Weyl.phase_zero,one_mul,sub_neg_eq_add]

theorem U_zero (x : H) : U 0 x = x := by
  rw [U,neg_zero,Gowdy.Weyl.W_zero]

theorem U_add (s r : ℝ) (x : H) : U s (U r x) = U (s+r) x := by
  rw [U,U,U,Gowdy.Weyl.W_mul]
  simp [Gowdy.Weyl.phase_zero,add_comm]

theorem U_continuous (x : H) : Continuous (fun s : ℝ => U s x) := by
  exact continuous_iff_continuousAt.mpr fun s =>
    Gowdy.Weyl.W_tendsto (continuous_neg.tendsto s) tendsto_const_nhds x

theorem U_J (s : ℝ) (p : ℂ[X]) : ⇑(U s (J p)) =ᵐ[volume] fun u => raw p (u+s) := by
  refine (U_ae _ _).trans ?_
  simpa only [sub_neg_eq_add] using Gowdy.Weyl.shift_ae (-s) (J_ae p)

def factor (s t : ℝ) := Real.exp (s/2)*Real.exp (-((Real.exp s-1)*t)/2)

theorem weight_add (x s : ℝ) : weight (x+s) = weight x * factor s (Real.exp x) := by
  rw [weight,weight,amp,amp,factor,← Real.exp_add,← Real.exp_add,Real.exp_add]
  congr 1
  ring

/-- In the original positive coordinate the action contains the square
root of the change-of-measure factor as well as argument scaling. -/
theorem U_formula (s : ℝ) (p : ℂ[X]) :
    ⇑(U s (J p)) =ᵐ[volume] fun x => (weight x : ℂ) *
      (factor s (Real.exp x) * p.eval ((Real.exp s * Real.exp x:ℝ):ℂ)) := by
  refine (U_J _ _).trans (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [raw,weight_add,Real.exp_add,mul_comm (Real.exp x),Complex.ofReal_mul,mul_assoc]

theorem raw_deriv (p : ℂ[X]) (x : ℝ) :
    HasDerivAt (raw p) (raw (corrected p) x) x := by
  have hd : HasDerivAt weight
      (weight x * ((1-Real.exp x)/2)) x := by
    have h := (((hasDerivAt_id' x).sub (Real.hasDerivAt_exp x)).div_const 2).exp
    unfold weight amp
    simpa only [one_mul,Pi.sub_apply] using h
  have he := (p.hasDerivAt (Real.exp x:ℂ)).scomp x (Real.hasDerivAt_exp x).ofReal_comp
  have h := hd.ofReal_comp.mul he
  convert h using 1
  · rw [raw,corrected_apply,euler_apply,eval_add,eval_smul,eval_mul,eval_mul,eval_sub,
      eval_one,eval_X,smul_eq_mul]
    simp only [Function.comp_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring

#print axioms J_inj
#print axioms U_add
#print axioms U_continuous
#print axioms U_formula
#print axioms raw_deriv
end ADM.Quantum.HalfFock.Dilation

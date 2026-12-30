import GravJointRateScale

/-! # Totality after polynomial weighting

A fixed unitary dilation turns the extra polynomial factor into
a bounded, strictly positive multiplier of the ordinary monomials.
-/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense law_pos)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

open HalfFock.Dilation (evolution evolution_ae factor)

def shield (m : ℕ) : ℂ[X] := (1+X)^m

private def scale3 : ℝ := Real.log 3

private theorem exp_scale3 : Real.exp scale3 = 3 := Real.exp_log (by norm_num)

private def damp (m : ℕ) (t : ℝ) : ℝ :=
  factor scale3 t * (1+3*t)^m

private theorem damp_positive (m : ℕ) {t : ℝ} (ht : 0 < t) : 0 < damp m t := by
  unfold damp factor
  positivity

private theorem damp_bound (m : ℕ) {t : ℝ} (ht : 0 < t) :
    damp m t ≤ Real.exp (scale3/2) * 3^m * Real.exp (1/3) * (Nat.factorial m : ℝ) := by
  have h0 : 0 < (Nat.factorial m : ℝ) := by positivity
  have h := (div_le_iff₀ h0).mp (Real.pow_div_factorial_le_exp (1/3+t)
    (show 0 ≤ 1/3 + t by positivity) m)
  rw [damp,factor,exp_scale3,show -((3-1)*t)/2 = -t by ring,
    show 1+3*t=3*(1/3+t) by ring,mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ (3:ℝ)^m)) (by positivity)) ?_
  rw [Real.exp_add,Real.exp_neg]
  exact le_of_eq (by field_simp)

private theorem damp_mem (m : ℕ) (v : Weighted) :
    MemLp (fun t => (damp m t:ℂ) * v t) 2 μ := by
  have hc : Continuous (fun t => (damp m t:ℂ)) := by unfold damp factor; fun_prop
  refine (Lp.memLp v).of_le_mul (c := Real.exp (scale3/2)*3^m*Real.exp (1/3)*
    (Nat.factorial m:ℝ)) (hc.aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable) ?_
  filter_upwards [law_pos] with t ht
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (damp_positive m ht)]
  exact mul_le_mul_of_nonneg_right (damp_bound m ht) (norm_nonneg _)

private theorem monomial_scaled (m n : ℕ) :
    ⇑(evolution scale3 (WJ (shield m * X^n))) =ᵐ[μ]
      fun t => (3:ℂ)^n * (damp m t:ℂ) * WJ (X^n) t := by
  filter_upwards [evolution_ae scale3 (WJ (shield m * X^n)),
    Rate.scaled_ae scale3 (WJ_ae (shield m * X^n)),WJ_ae (X^n)] with t a b h
  rw [a,b,h,exp_scale3,shield,damp]
  simp only [eval_mul,eval_pow,eval_add,eval_one,eval_X,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_add,Complex.ofReal_one,mul_pow]
  ring

theorem shield_total (m : ℕ) (h : Weighted)
    (hh : ∀ n : ℕ, ⟪h,WJ (shield m * X^n)⟫_ℂ = 0) : h = 0 := by
  let v := evolution scale3 h
  let g : Weighted := (damp_mem m v).toLp _
  have hg : ⇑g =ᵐ[μ] fun t => (damp m t:ℂ) * v t := (damp_mem m v).coeFn_toLp
  have eg : g = 0 := by
    apply weighted_total
    intro n
    have e : (3:ℂ)^n * ⟪g,WJ (X^n)⟫_ℂ =
        ⟪v,evolution scale3 (WJ (shield m * X^n))⟫_ℂ := by
      rw [L2.inner_def,L2.inner_def,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hg,monomial_scaled m n] with t a b
      rw [a,b,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
      ring
    rw [show v = evolution scale3 h from rfl,(evolution scale3).inner_map_map,hh] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  apply (evolution scale3).injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hg,Lp.coeFn_zero ℂ 2 μ,law_pos] with t a b ht
  rw [eg,b] at a
  rw [b]
  exact (mul_eq_zero.mp a.symm).resolve_left (Complex.ofReal_ne_zero.mpr (damp_positive _ ht).ne')

#print axioms shield_total
end ADM.Quantum.GravJoint.Local

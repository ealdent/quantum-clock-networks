import Formal.ClockIntervenePlusLaw

/-! The state obtained by applying a real linear combination of the uniform projection and the identity on the commands. No normalization or inverse probabilities. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Filter
open scoped Classical
variable {I : Type}
variable [Fintype I]

def cross (R : Table (I × A)) (x y : I × A) :=
  (Fintype.card I:ℂ)⁻¹ * (∑ i, R (i,x.2) y) +
  (Fintype.card I:ℂ)⁻¹ * (∑ i, R x (i,y.2))

def residual (R : Table (I × A)) (u v : ℝ) (x y : I × A) :=
  (u:ℂ)^2 * kept R x y - (u:ℂ)*v * cross R x y + (v:ℂ)^2 * R x y

theorem residual_positive {R : Table (I × A)} (s : Positive R) (u v : ℝ) :
    Positive (residual R u v) := by
  obtain ⟨D,inst,f,h⟩ := s
  let g (x : I × A) (d : D) := (Fintype.card I:ℂ)⁻¹ * ∑ i, f (i,x.2) d
  have l (x y : I × A) :
      (Fintype.card I:ℂ)⁻¹ * (∑ i, R (i,x.2) y) = ∑ d, g x d * conj (f y d) := by
    simp only [g,h,mul_assoc,sum_mul,← mul_sum]
    rw [sum_comm]
  have r (x y : I × A) :
      (Fintype.card I:ℂ)⁻¹ * (∑ i, R x (i,y.2)) = ∑ d, f x d * conj (g y d) := by
    simp only [g,h,map_mul,map_sum,map_inv₀,map_natCast]
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun _ _ => by rw [← mul_sum]; ring
  have k (x y : I × A) : kept R x y = ∑ d, g x d * conj (g y d) := by
    change (Fintype.card I:ℂ)⁻¹ * ((Fintype.card I:ℂ)⁻¹ *
      (∑ i, ∑ j, R (i,x.2) (j,y.2))) = _
    rw [mul_sum (a := (Fintype.card I:ℂ)⁻¹) (s := (univ : Finset I))]
    simp only [show ∀ i, (Fintype.card I:ℂ)⁻¹ * (∑ j, R (i,x.2) (j,y.2)) =
      ∑ d, f (i,x.2) d * conj (g y d) from fun i => r _ y]
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [g,← sum_mul,mul_assoc]
  refine ⟨D,inst,fun x d => u * g x d - v * f x d,?_⟩
  intro x y
  rw [residual,cross,l x y,r x y,k x y,h x y]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib,map_sub,map_mul,conj_ofReal]
  exact sum_congr rfl fun _ _ => by ring

variable [Fintype A]

theorem cross_trace (R : Table (I × A)) : total (cross R) = 2 * total (reduced R) := by
  simp only [total,cross,Fintype.sum_prod_type,reduced]
  rw [sum_comm,two_mul,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm]

theorem kept_trace [Nonempty I] (R : Table (I × A)) :
    total (kept R) = total (reduced R) := by
  have a : (Fintype.card I:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [total,kept,tensor,withProgram,plus,Fintype.sum_prod_type,← mul_sum,
    sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ a,one_mul]

theorem residual_trace [Nonempty I] {R : Table (I × A)} (s : State R) (u v : ℝ) :
    (total (residual R u v)).re = (u^2 - 2*u*v) * rate R + v^2 := by
  have h : total (residual R u v) =
      ((u:ℂ)^2 * total (kept R) - (u:ℂ)*v * total (cross R) + (v:ℂ)^2 * total R) := by
    simp only [total,residual,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [h,kept_trace,cross_trace,s.one,← real_trace (positive s.gram)]
  unfold rate
  norm_cast
  ring

theorem residual_weight (R E : Table (I × A)) (u v : ℝ) :
    (weight (residual R u v) E).re =
      u^2 * (weight (kept R) E).re - u*v * (weight (cross R) E).re +
      v^2 * (weight R E).re := by
  have h : weight (residual R u v) E =
      ((u:ℂ)^2 * weight (kept R) E - ((u*v : ℝ):ℂ) * weight (cross R) E +
      (v:ℂ)^2 * weight R E) := by
    simp only [weight,residual,add_mul,sub_mul,mul_assoc,ofReal_mul,mul_sum,
      sum_sub_distrib,sum_add_distrib]
  rw [h,← ofReal_pow,← ofReal_pow]
  simp only [add_re,sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility

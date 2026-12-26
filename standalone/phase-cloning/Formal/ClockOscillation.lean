import Formal.ClockFourier

/-!
The cycle Poincaré inequality with its exact constant, proved by
summing the mode estimates. The first complex harmonic attains it.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

theorem cycle_bound (u : ZMod n → ℂ) (h : ∑ i, u i = 0) :
    baseRate n * weight u ≤ weight (grad u) := by
  have zero : fourier u 0 = 0 := by simp [fourier,h]
  have p : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply le_of_mul_le_mul_left _ p
  rw [mul_left_comm,← parseval,← parseval,weight,weight,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases e : i = 0
  · rw [e,zero,map_zero,mul_zero]; exact Complex.normSq_nonneg _
  rw [fourier_grad,Complex.normSq_mul,mul_comm (baseRate n)]
  exact mul_le_mul_of_nonneg_left (harmonic_gap e) (Complex.normSq_nonneg _)

omit [Fact (2 < n)] in
def avg (u : ZMod n → ℂ) : ℂ := (∑ i, u i) / n

theorem blank_variance (u : ZMod n → ℂ) :
    weight (fun i => u i - avg u) ≤ (baseRate n)⁻¹ * weight (grad u) := by
  have p : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have z : ∑ i, (u i - avg u) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,avg,mul_div_cancel₀ _ p,sub_self]
  have eq : grad (fun i => u i - avg u) = grad u := funext fun _ => sub_sub_sub_cancel_right ..
  rw [le_inv_mul_iff₀ base_pos,← eq]
  exact cycle_bound _ z

theorem first_sum : ∑ i : ZMod n, ZMod.stdAddChar i = 0 := by
  have h : (1:ZMod n) ≠ 0 := by
    simpa using (next_ne (0:ZMod n)).symm
  simpa [h] using harmonic_sum (1:ZMod n)

theorem first_grad (i : ZMod n) :
    Complex.normSq (grad ZMod.stdAddChar i) = baseRate n := by
  have e := ZMod.stdAddChar.map_add_eq_mul (i-1) 1
  rw [sub_add_cancel] at e
  rw [grad,e,← mul_sub_one,Complex.normSq_mul,harmonic_unit,one_mul,← neg_sub,
    Complex.normSq_neg,first_chord]

theorem first_weight :
    weight (grad (ZMod.stdAddChar (N := n))) = (n:ℝ)*baseRate n := by
  simp only [weight,first_grad,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

omit [Fact (2 < n)] in
theorem backwards (u : ZMod n → ℂ) :
    ∑ i, Complex.normSq (u i - u (i+1)) = weight (grad u) := by
  rw [weight,← Equiv.sum_comp (Equiv.addRight (1:ZMod n))
    (fun i => Complex.normSq (grad u i))]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight,grad,add_sub_cancel_right]
  rw [← neg_sub,Complex.normSq_neg]

theorem cycle_energy (u : ZMod n → ℂ) :
    (∑ i, ∑ j, Laplacian.edge (graph n).Adj u i j) / 2 = weight (grad u) := by
  have e (i j : ZMod n) :
      Laplacian.edge (graph n).Adj u i j =
      (if j = i-1 then Complex.normSq (u i - u j) else 0) +
      (if j = i+1 then Complex.normSq (u i - u j) else 0) := by
    by_cases a : j = i-1
    · subst j; simp [Laplacian.edge,graph,diff i]
    simp [Laplacian.edge,graph,a]
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rw [backwards]
  change (weight (grad u) + weight (grad u)) / 2 = _
  ring

end ClockNetwork.Circle

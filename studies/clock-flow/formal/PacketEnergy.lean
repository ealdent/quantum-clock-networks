import ClockFlow.CodeLimit
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A creation estimate for a finite sum of bounded Weyl terms.
D is the square root of the energy restricted to the form domain.
For the recurrence take the physical norm on G, without completing. -/
noncomputable section
namespace ClockFlow.Scattering
open Filter Topology Real Finset
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {D : G →ₗ[ℂ] E} {B : G →ₗ[ℂ] G} {x : G} {L M t m β k A : ℝ}

structure Device (D : G →ₗ[ℂ] E) (B : G →ₗ[ℂ] G) (x : G) (L M : ℝ) : Prop where
  pos : 0 ≤ L
  add : 0 ≤ M
  norm : ‖x‖=1
  blank : D x=0
  bound : ∀ x, ‖B x‖ ≤ L*‖x‖
  cost : ∀ x, ‖D (B x)‖ ≤ L*‖D x‖+M*‖x‖

namespace Device
variable (d : Device D B x L M)
include d

theorem powers (n : ℕ) : ‖(B^n) x‖ ≤ L^n := by
  induction n with
  | zero => simp [d.norm]
  | succ n h =>
    rw [pow_succ',Module.End.mul_apply,pow_succ']
    exact (d.bound _).trans (mul_le_mul_of_nonneg_left h d.pos)

theorem growth (n : ℕ) :
    ‖D ((B^(n+1)) x)‖ ≤ (n+1:ℝ)*L^n*M := by
  induction n with
  | zero => simpa [d.blank,d.norm] using d.cost x
  | succ n h =>
    rw [pow_succ' B,Module.End.mul_apply]
    apply (d.cost _).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left h d.pos)
      (mul_le_mul_of_nonneg_left (d.powers (n+1)) d.add)).trans_eq
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    ring

theorem partial_cost (s : 0 ≤ t) (n : ℕ) :
    (∑ j ∈ range n, t^j/(j.factorial:ℝ)*‖D ((B^j) x)‖) ≤ t*M*exp (t*L) := by
  cases n with
  | zero => simp only [sum_range_zero]; exact mul_nonneg (mul_nonneg s d.add) (exp_pos _).le
  | succ n =>
    rw [sum_range_succ']
    simp only [pow_zero,Module.End.one_apply,d.blank,norm_zero,mul_zero,add_zero]
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg
      (mul_nonneg s d.pos) n) (mul_nonneg s d.add))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    apply (mul_le_mul_of_nonneg_left (d.growth i) (by positivity :
      0 ≤ t^(i+1)/(↑(i+1).factorial:ℝ))).trans_eq
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [mul_pow,pow_succ t]
    have z : (0:ℝ) < (i.factorial:ℝ) := by positivity
    field_simp

end Device

theorem scaling (p : 0 < m) (b : 0 < β) (a : 0 ≤ A) (e : 0≤t)
    (h : t ≤ L*√m) (w : k=m*β/4) :
    A/k*t^2 ≤ 4*A*L^2/β := by
  rw [w]
  have y := pow_le_pow_left₀ e h 2
  rw [mul_pow,sq_sqrt p.le] at y
  apply (mul_le_mul_of_nonneg_left y (by positivity : 0≤A/(m*β/4))).trans_eq
  field_simp

end ClockFlow.Scattering

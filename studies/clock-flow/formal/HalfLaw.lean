import ClockFlow.Coverage

/-! A single nearest-neighbor clock attaining the sustained price.
The laws of its nodes and of complete tails telescope exactly. -/
noncomputable section
namespace ClockFlow.HalfLine
open Prediction Real Finset Filter Topology Sustained
variable {a q : ℝ}

structure Rates (a q : ℝ) : Prop where
  left : 0 < a
  right : a < 1
  pos : 0 < q
  small : q < 1

def den (a q : ℝ) (n : ℕ) := a+(2-a)*(q^n)^2

def mass (a q : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => 2*a*(1-a)*(1-q^2)*(q^n)^2 / (den a q n * den a q (n+1))

namespace Rates
variable (h : Rates a q)
include h

theorem positive (n : ℕ) : 0 < den a q n := by
  have p := h.left
  have t : 0 < 2-a := by linarith [h.right]
  unfold den
  positivity

omit h in
theorem step (n : ℕ) : den a q (n+1) = q^2*den a q n+a*(1-q^2) := by
  rw [den,den,pow_succ]
  ring

theorem sep : 0 < 1-q^2 := by nlinarith [h.pos,h.small]

theorem nonzero (n : ℕ) : 0 < mass a q n := by
  cases n with
  | zero => exact h.left
  | succ n =>
    have p := h.left
    have r := sub_pos.mpr h.right
    have u := h.sep
    have e := h.pos
    have v := h.positive n
    have w := h.positive (n+1)
    rw [mass]
    positivity

omit h in
theorem first (a q : ℝ) : den a q 0 = 2 := by simp [den]

theorem tail_positive (n : ℕ) : 0 < tail a q n := by
  have p := sub_pos.mpr h.right
  have r := h.pos
  exact div_pos (by positivity) (h.positive _)

theorem split (n : ℕ) : tail a q n = mass a q (n+1)+tail a q (n+1) := by
  rw [mass]
  change 2*(1-a)*(q^n)^2 / den a q n =
    _ + 2*(1-a)*(q^(n+1))^2 / den a q (n+1)
  have p := h.positive n
  have r := h.positive (n+1)
  field_simp
  rw [step n,pow_succ]
  ring

theorem before (n : ℕ) : (∑ j ∈ range (n+1), mass a q j) = 1-tail a q n := by
  induction n with
  | zero =>
    rw [sum_range_succ,sum_range_zero,zero_add,mass,tail,pow_zero]
    ring_nf
  | succ n ih =>
    rw [sum_range_succ,ih,h.split n]
    ring

theorem infinite : HasSum (mass a q) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => (h.nonzero n).le) _).mpr
  apply (tendsto_add_atTop_iff_nat 1).mp
  have a0 := ne_of_gt h.left
  have u := (tendsto_pow_atTop_nhds_zero_of_lt_one h.pos.le h.small).pow 2
  have l := ((u.const_mul (2*(1-a))).div ((u.const_mul (2-a)).const_add a) (by simpa))
  simp at l
  simp_rw [h.before]
  simpa only [sub_zero,tail] using l.const_sub 1

end Rates
end ClockFlow.HalfLine

import ModularTime.AreaOrbitCoefficients

/-! Convergence and domination of the partial sums used for bounded
dilation readings. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset Filter Topology
set_option maxHeartbeats 1150000

def orders (n : ℕ) := (range n).erase 0

theorem orders_pos (n : ℕ) : ∀ k ∈ orders n, 0 < k :=
  fun _ hk => Nat.pos_of_ne_zero (mem_erase.mp hk).1

def part (n : ℕ) (A t : ℝ) := ∑ k ∈ orders n, mode (rapid A) k * sin (k*t)

theorem visible (A t : ℝ) :
    Tendsto (fun n => part n A t) atTop (𝓝 (arctan (A*sin t))) := by
  have h := angle_series t (rapid_eq A).1
  rw [(rapid_eq A).2.1] at h
  refine h.tendsto_sum_nat.congr (fun n => ?_)
  cases n <;> simp [part,orders]

def allowance (A : ℝ) := 2*(√(1+A^2)-1)

theorem part_bound (n : ℕ) (A t : ℝ) :
    ‖part n A t‖ ≤ √(π^2/6 * allowance A) := by
  have h := weighted_square (orders_pos n) (fun k => mode (rapid A) k * sin (k*t))
  refine le_sqrt_of_sq_le (h.trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (score_energy A _ (orders_pos n))) (by positivity)))
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [norm_mul,mul_pow]
  apply mul_le_of_le_one_right (sq_nonneg _)
  simpa [Real.norm_eq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (k*t)) 2

theorem part_as_signal (s : Finset ℕ) (A θ : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    ∑ j ∈ s, part n (A j) (2*j*t+θ j) =
    ∑ k ∈ orders n, signal s k (fun j => k*θ j - π/2) (fun j => mode (rapid (A j)) k) t := by
  unfold part signal
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  unfold wave
  rw [smul_eq_mul,mul_comm (mode _ _),← Real.cos_sub_pi_div_two]
  push_cast
  congr 2
  ring

end ModularTime.Gowdy.Typical

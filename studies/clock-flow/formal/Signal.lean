import ClockFlow.WeakWave

/-! A residual D n = q^n v - C_n(T)e. The price of transmitting it
to a far port is a Pythagorean identity. -/
noncomputable section
namespace ClockFlow.Backward
open Module Filter Topology Sustained Distance
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {q : ℝ}

structure Signal (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (q : ℝ) where
  T : End ℝ Y
  v : Y
  e : Y
  pos : 0 < q
  small : q < 1
  sym : T.IsSymmetric
  base : T v = pole q • v
  orth : inner ℝ v e = 0
  moment : ∀ n, inner ℝ e (op T n e) = q^n*‖e‖^2

namespace Signal
variable (S : Signal Y q)

def D (n : ℕ) := q^n • S.v - op S.T n S.e

theorem reflect (k n : ℕ) :
    (2:ℝ) • op S.T n (S.D (k+n)) = S.D k+S.D (k+2*n) := by
  rw [D,D,D,map_sub,map_smul,eigen _ S.base,smul_sub,pair,smul_smul,smul_smul,
    twice S.pos,add_smul]
  abel

theorem decay [CompleteSpace Y] (x : Y) :
    Tendsto (fun n => inner ℝ x (S.D n)) atTop (𝓝 0) := by
  have u := tendsto_pow_atTop_nhds_zero_of_lt_one S.pos.le S.small
  have b (n : ℕ) : ‖op S.T n S.e‖ ≤ ‖S.e‖ := by
    have w := cross S.sym S.moment n 0
    rw [zero_add,zero_add,pow_zero,real_inner_self_eq_norm_sq] at w
    have p := pow_le_one₀ S.pos.le S.small.le (n := 2*n)
    nlinarith [norm_nonneg S.e,mul_le_of_le_one_left (sq_nonneg ‖S.e‖) p]
  simpa only [D,inner_sub_right,real_inner_smul_right,zero_mul,sub_zero] using
    (u.mul_const (inner ℝ x S.v)).sub (weak S.sym S.pos S.small S.moment b x)

theorem energy (n : ℕ) : ‖S.D n‖^2 =
    (q^n)^2*‖S.v‖^2+(1+(q^n)^2)/2*‖S.e‖^2 := by
  have w := cross S.sym S.moment n 0
  rw [zero_add,zero_add,pow_zero,real_inner_self_eq_norm_sq,mul_comm 2 n,pow_mul] at w
  rw [D,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    ← symmetric _ S.sym,eigen _ S.base,real_inner_smul_left,S.orth]
  linarith

theorem budget : Tendsto (fun n => ‖S.D n‖^2) atTop (𝓝 (‖S.e‖^2/2)) := by
  have u := (tendsto_pow_atTop_nhds_zero_of_lt_one S.pos.le S.small).pow 2
  simp_rw [S.energy]
  convert (u.mul_const (‖S.v‖^2)).add (((u.const_add 1).div_const 2).mul_const (‖S.e‖^2)) using 2
  ring

theorem nonzero_mean (r : ℝ) (k : ℕ) {x : Y} (h : inner ℝ x (S.D k) = r) :
    ∀ n, 2*inner ℝ (op S.T n x) (S.D (k+n)) =
      r+inner ℝ x (S.D (k+2*n)) := by
  intro n
  rw [symmetric _ S.sym,← real_inner_smul_right,S.reflect,inner_add_right,h]

end Signal
end ClockFlow.Backward

import HalfUnitaryMoments

/-! # Every polynomial is an entire vector for every smeared field -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace Filter
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000

private theorem pair_step (f : R) (n : ℕ) :
    ‖embed (field f ^ (2*(n+1)))‖ ≤
      4*((n:ℝ)+1)*variance f * ‖embed (field f ^ (2*n))‖ := by
  have hv := variance_nonneg f
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [show 2*(n+1) = 2*n+1+1 by omega,norm_power_succ,norm_power_succ]
  push_cast
  calc
    _ ≤ 4*((n:ℝ)+1) * variance f *
        (4*((n:ℝ)+1) * variance f * ‖embed (field f ^ (2*n))‖^2) := by
      gcongr <;> linarith
    _ = _ := by ring

private def major (f : R) (r : ℝ) (n : ℕ) :=
  r^n / n.factorial * Real.sqrt ‖embed (field f ^ (2*n))‖

private theorem major_nonneg (f : R) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ major f r n := by
  unfold major
  positivity

private theorem major_step (f : R) (r : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * major f r (n+1)^2 ≤
      4*r^2*variance f * major f r n ^ 2 := by
  unfold major
  rw [mul_pow,Real.sq_sqrt (norm_nonneg _),mul_pow (r^n/_),Real.sq_sqrt (norm_nonneg _)]
  have h := pair_step f n
  calc
    _ ≤ ((n:ℝ)+1) * ((r^(n+1) / (↑((n+1).factorial):ℝ)) ^ 2 *
        (4*((n:ℝ)+1)*variance f * ‖embed (field f ^ (2*n))‖)) := by gcongr
    _ = _ := by
      rw [Nat.factorial_succ,pow_succ]
      push_cast
      field_simp
      ring

private theorem major_sum (f : R) {r : ℝ} (hr : 0 ≤ r) : Summable (major f r) := by
  apply summable_of_ratio_norm_eventually_le (show (1/2:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (16*r^2*variance f))] with n hn
  rw [Real.norm_of_nonneg (major_nonneg _ hr _),Real.norm_of_nonneg (major_nonneg _ hr _)]
  apply (sq_le_sq₀ (major_nonneg _ hr _) (mul_nonneg (by norm_num) (major_nonneg _ hr _))).mp
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
  refine (major_step f r n).trans ?_
  have e := mul_le_mul_of_nonneg_right hn (sq_nonneg (major f r n))
  nlinarith [sq_nonneg (major f r n)]

def coefficient (z : ℂ) (n : ℕ) := z^n / n.factorial

def term (f : R) (z : ℂ) (p : P) (n : ℕ) : Space :=
  coefficient z n • embed (field f ^ n * p)

theorem term_norm (f : R) (z : ℂ) (p : P) (n : ℕ) :
    ‖term f z p n‖ = ‖z‖^n / n.factorial * ‖embed (field f ^ n * p)‖ := by
  rw [term,norm_smul,coefficient,norm_div,norm_pow,Complex.norm_natCast]

theorem entire (f : R) (z : ℂ) (p : P) :
    Summable (fun n => ‖term f z p n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((major_sum f (norm_nonneg z)).mul_right (Real.sqrt ‖embed (adj p*p)‖))
  intro n
  rw [term_norm,major,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.sqrt_mul (norm_nonneg _)]
  exact Real.le_sqrt_of_sq_le (power_bound p f n)

def wave (f : R) (z : ℂ) : P →ₗ[ℂ] Space where
  toFun p := ∑' n, term f z p n
  map_add' p q := by
    have e : term f z (p+q) = fun n => term f z p n + term f z q n := by
      funext n
      rw [term,term,term,mul_add,map_add,smul_add]
    rw [e,Summable.tsum_add (entire f z p).of_norm (entire f z q).of_norm]
  map_smul' c p := by
    have e : term f z (c • p) = fun n => c • term f z p n := by
      funext n
      rw [term,term,mul_smul_comm,map_smul,smul_comm]
    rw [e,(entire f z p).of_norm.tsum_const_smul]
    rfl

theorem wave_sum (f : R) (z : ℂ) (p : P) :
    HasSum (term f z p) (wave f z p) := (entire f z p).of_norm.hasSum

theorem wave_zero (f : R) (p : P) : wave f 0 p = embed p := by
  refine (wave_sum f 0 p).unique ?_
  have e : term f 0 p 0 = embed p := by simp [term,coefficient]
  rw [← e]
  apply hasSum_single
  intro n hn
  simp [term,coefficient,zero_pow hn]

#print axioms entire
#print axioms wave_sum
#print axioms wave_zero
end ADM.Quantum.HalfFock

import ClockFlow.EarlyRecovery

/-! Construct the commuting square root needed for the rotation
without adding a functional calculus hypothesis. The iteration is norm
convergent even for contractions with both band edges present. -/
noncomputable section
namespace ClockFlow.Rotation
open Module Filter Topology
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def scalar : ℕ → ℝ
  | 0 => 0
  | n+1 => (1+scalar n*scalar n)/2

def step (S : Y →L[ℝ] Y) : ℕ → Y →L[ℝ] Y
  | 0 => 0
  | n+1 => (1/2:ℝ) • (S*S+step S n * step S n)

theorem scalar_bound (n : ℕ) : scalar n ∈ Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => simp [scalar]
  | succ n h =>
    rw [scalar]
    constructor <;> nlinarith [h.1,h.2]

theorem scalar_mono : Monotone scalar := by
  apply monotone_nat_of_le_succ
  intro n
  rw [scalar]
  nlinarith [sq_nonneg (scalar n-1)]

variable {S : Y →L[ℝ] Y}

theorem step_bound (h : ‖S‖ ≤ 1) (n : ℕ) : ‖step S n‖ ≤ scalar n := by
  induction n with
  | zero => simp [step,scalar]
  | succ n ih =>
    rw [step,scalar,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have w := (norm_mul_le S S).trans (mul_le_mul h h (norm_nonneg _) zero_le_one)
    have u := (norm_mul_le (step S n) (step S n)).trans
      (mul_le_mul ih ih (norm_nonneg _) (scalar_bound n).1)
    linarith [norm_add_le (S*S) (step S n*step S n)]

theorem step_delta (h : ‖S‖ ≤ 1) {m n : ℕ} (k : m ≤ n) :
    ‖step S n-step S m‖ ≤ scalar n-scalar m := by
  induction m generalizing n with
  | zero => simpa [step,scalar] using step_bound h n
  | succ m ih =>
    obtain _|n := n
    · omega
    have d := ih (show m ≤ n by omega)
    rw [step,step,← smul_sub,add_sub_add_left_eq_sub,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have v := (norm_mul_le _ _).trans
      (mul_le_mul (step_bound h n) d (norm_nonneg _) (scalar_bound n).1)
    have w := (norm_mul_le _ _).trans
      (mul_le_mul d (step_bound h m) (norm_nonneg _) (sub_nonneg.mpr (scalar_mono (by omega))))
    have g := norm_add_le (step S n * (step S n - step S m)) ((step S n-step S m)*step S m)
    rw [mul_sub,sub_mul,sub_add_sub_cancel] at g
    rw [mul_sub] at v
    rw [sub_mul] at w
    rw [scalar,scalar]
    linarith

theorem step_converges [CompleteSpace Y] (h : ‖S‖ ≤ 1) :
    ∃ X, Tendsto (step S) atTop (𝓝 X) := by
  apply cauchySeq_tendsto_of_complete
  have hs := (tendsto_atTop_ciSup scalar_mono ⟨1,by
    rintro _ ⟨n,rfl⟩
    exact (scalar_bound n).2⟩).cauchySeq
  rw [Metric.cauchySeq_iff'] at hs ⊢
  intro ε he
  obtain ⟨N,a⟩ := hs ε he
  refine ⟨N,fun n hn => ?_⟩
  have d := a n hn
  rw [Real.dist_eq] at d
  rw [dist_eq_norm]
  exact (step_delta h hn).trans_lt (lt_of_le_of_lt (le_abs_self _) d)

end ClockFlow.Rotation

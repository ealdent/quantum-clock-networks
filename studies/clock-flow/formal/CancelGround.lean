import ClockFlow.RecoveryLimit

/-! Remove the exponentially amplified component of a test on an
early site. g is its stationary projection and g+b is a vector
supported at the source with that same projection. -/
noncomputable section
namespace ClockFlow.Backward.Reading
open Module Filter Topology Sustained Distance
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {q : ℝ}
    {S : Signal Y q} (R : Reading S)

structure Early (k : ℕ) (x : Y) where
  g : Y
  b : Y
  base : S.T g = pole q • g
  crossGround : inner ℝ g S.e = 0
  crossBand : inner ℝ b S.v = 0
  match0 : inner ℝ b S.e = inner ℝ g S.v
  matchAll : ∀ m, inner ℝ b (op S.T m S.e) = q^m*inner ℝ b S.e
  boundedX : ∀ m, ‖op S.T m (x-g)‖ ≤ ‖x-g‖
  boundedB : ∀ m, ‖op S.T m b‖ ≤ ‖b‖
  source : ∀ m, R.B m (op S.T m (g+b)) = 0
  early : ∀ n, R.B (k+n) (op S.T n x) = 0

variable {R} {k : ℕ} {x : Y} (A : R.Early k x)

namespace Early

theorem orthogonal (n : ℕ) :
    inner ℝ (op S.T n (A.g+A.b)) (S.D n) = 0 := by
  have h := pair S.T n 0 S.e
  rw [zero_add,zero_add,op,End.one_apply] at h
  have c : 2*inner ℝ (op S.T n A.b) (op S.T n S.e) =
      (1+q^(2*n))*inner ℝ A.g S.v := by
    rw [symmetric _ S.sym,← real_inner_smul_right,h,inner_add_right,A.matchAll,A.match0]
    ring
  rw [map_add,Signal.D,inner_add_left,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,symmetric _ S.sym _ A.b S.v,
    eigen _ S.base,real_inner_smul_right,A.crossBand,eigen _ A.base,
    real_inner_smul_left,real_inner_smul_left,← symmetric _ S.sym _ A.g S.e,
    eigen _ A.base,real_inner_smul_left,A.crossGround,← mul_assoc,scaled_wave S.pos,← pow_mul]
  linarith

def scale (q : ℝ) (k n : ℕ) := wave n (pole q)/wave (k+n) (pole q)

theorem ratio {q : ℝ} (p : 0 < q) (h : q < 1) (k n : ℕ) :
    scale q k n ∈ Set.Icc (0:ℝ) 1 ∧
      scale q k n * wave (k+n) (pole q) = wave n (pole q) := by
  simp only [scale,pole,exterior p]
  have b := pow_le_pow_of_le_one p.le h.le (show n ≤ k+n by omega)
  have u := mul_le_one₀ (pow_le_one₀ p.le h.le (n := n))
    (pow_pos p (k+n)).le (pow_le_one₀ p.le h.le)
  refine ⟨⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩,
    div_mul_cancel₀ _ (by positivity)⟩
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr u)]

def test (n : ℕ) := op S.T n x - scale q k n • op S.T (k+n) (A.g+A.b)

theorem small (n : ℕ) : ‖A.test n‖ ≤ ‖x-A.g‖+‖A.b‖ := by
  obtain ⟨⟨p,h⟩,s⟩ := ratio S.pos S.small k n
  have a : A.test n = op S.T n (x-A.g) - scale q k n • op S.T (k+n) A.b := by
    rw [test,map_add,map_sub,eigen _ A.base,eigen _ A.base,smul_add,smul_smul,s]
    abel
  rw [a]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg p]
  exact add_le_add (A.boundedX n)
    ((mul_le_of_le_one_left (norm_nonneg _) h).trans (A.boundedB _))

theorem estimate (n : ℕ) :
    |inner ℝ (op S.T n x) (S.D (k+n))| ≤
      (‖x-A.g‖+‖A.b‖)*‖S.D (k+n)-R.B (k+n) (S.D (k+n))‖ := by
  have z : R.B (k+n) (A.test n) = 0 := by
    rw [test,map_sub,map_smul,A.early,A.source,smul_zero,sub_zero]
  have w := (abs_real_inner_le_norm (A.test n)
    (S.D (k+n)-R.B (k+n) (S.D (k+n)))).trans
      (mul_le_mul_of_nonneg_right (A.small n) (norm_nonneg _))
  rwa [inner_sub_right,← R.sym,z,inner_zero_left,sub_zero,test,inner_sub_left,
    real_inner_smul_left,A.orthogonal,mul_zero,sub_zero] at w

end Early
end ClockFlow.Backward.Reading

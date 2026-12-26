import ClockFlow.RootSeries

/-! A symmetric contraction S admits a commuting symmetric partner R
with S² + R² = I. Only norm convergence of polynomials is needed. -/
noncomputable section
namespace ClockFlow.Rotation
open Module Filter Topology
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {S : Y →L[ℝ] Y}

theorem step_sym (p : S.toLinearMap.IsSymmetric) (n : ℕ) (x y : Y) :
    inner ℝ (step S n x) y = inner ℝ x (step S n y) := by
  have h (a b : Y) : inner ℝ (S a) b = inner ℝ a (S b) := p a b
  induction n generalizing x y with
  | zero => simp [step]
  | succ n ih =>
    simp only [step,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply,real_inner_smul_left,real_inner_smul_right,
      inner_add_left,inner_add_right,h,ih]

theorem step_comm (S : Y →L[ℝ] Y) (n : ℕ) :
    S*step S n = step S n*S := by
  induction n with
  | zero => simp [step]
  | succ n ih =>
    have a (x : Y) : S (step S n x) = step S n (S x) := DFunLike.congr_fun ih x
    ext x
    simp only [step,ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply,map_smul,map_add,a]

structure Partner (S : Y →L[ℝ] Y) where
  R : Y →L[ℝ] Y
  sym : ∀ x y : Y, inner ℝ (R x) y = inner ℝ x (R y)
  comm : ∀ x, S (R x) = R (S x)
  sq : ∀ x, S (S x)+R (R x) = x

theorem partner [CompleteSpace Y] (h : ‖S‖ ≤ 1) (p : S.toLinearMap.IsSymmetric) :
    Nonempty (Partner S) := by
  obtain ⟨X,u⟩ := step_converges h
  have z (v : Y) : Tendsto (fun n => step S n v) atTop (𝓝 (X v)) :=
    ((ContinuousLinearMap.apply ℝ Y v).continuous.tendsto X).comp u
  have s (x y : Y) : inner ℝ (X x) y = inner ℝ x (X y) := by
    refine tendsto_nhds_unique ((z x).inner tendsto_const_nhds) ?_
    simp_rw [step_sym p]
    exact tendsto_const_nhds.inner (z y)
  have c : S*X = X*S := by
    refine tendsto_nhds_unique (u.const_mul S) ?_
    simp_rw [step_comm]
    exact u.mul_const S
  have e : X = (1/2:ℝ) • (S*S+X*X) := by
    apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr u)
    simp_rw [step]
    exact ((u.mul u).const_add _).const_smul _
  refine ⟨1-X,?_,?_,?_⟩
  · intro x y
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply,inner_sub_left,inner_sub_right,s]
  · intro x
    exact DFunLike.congr_fun (show S*(1-X)=(1-X)*S by rw [mul_sub,sub_mul,c,mul_one,one_mul]) x
  intro x
  have f : S*S + (1-X)*(1-X) = 1 := by
    have w : S*S + X*X = (2:ℝ) • X := by
      conv_rhs => rw [e,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
    rw [mul_sub,mul_one,sub_mul,one_mul,← add_sub_assoc]
    rw [show S*S+(1-X)-(X-X*X) = S*S+X*X+1-(2:ℝ) • X by rw [two_smul]; abel,w]
    abel
  exact DFunLike.congr_fun f x

end ClockFlow.Rotation

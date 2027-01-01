import ModularTime.AreaSupport

/-! The square-root price bound also holds for full covariance
observations, including distinct phases. No triangle inequality for
a hyperbolic metric is needed as a hypothesis. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Real Finset
set_option maxHeartbeats 1200000

def combine (s t : ℝ) (A B : Cov) : Cov :=
  ⟨s*A.P+t*B.P,s*A.Q+t*B.Q,s*A.R+t*B.R⟩

variable {A B V : Cov}

theorem combine_det (ha : A.ground) (hb : B.ground) (s t : ℝ) :
    (combine s t A B).det = (s+t)^2+s*t*A.loss B := by
  have h := ha.2
  have k := hb.2
  unfold det at h k
  unfold det combine loss form
  dsimp only
  linarith only [congrArg (fun z => s^2*z) h,congrArg (fun z => t^2*z) k]

theorem loss_zero (ha : A.ground) (hv : V.ground) (he : A.loss V = 0) : A = V := by
  have h := trace_identity A V
  have hf : A.form V = 2 := sub_eq_zero.mp he
  rw [hf,ha.2,hv.2] at h
  have hp : A.P = V.P := by nlinarith only [h,sq_nonneg (A.R*V.P-V.R*A.P)]
  have hn : A.R*V.P-V.R*A.P = 0 := by nlinarith only [h,sq_nonneg (V.P-A.P)]
  rw [hp,← sub_mul] at hn
  have hr := sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right hv.1.ne')
  have hq : A.Q = V.Q := by
    have h1 := ha.2
    have h2 := hv.2
    unfold det at h1 h2
    rw [hp,hr] at h1
    exact mul_left_cancel₀ hv.1.ne' (by linarith only [h1,h2])
  cases A
  cases V
  congr

theorem root_price (ha : A.ground) (hb : B.ground) (hv : V.ground) :
    2*√(A.price B) ≤ √(A.loss V)+√(B.loss V) := by
  have hx := nonneg ha hv.phys
  have hy := nonneg hb hv.phys
  have hp := price_nonneg ha hb
  have pr : A.price B*4 ≤ A.loss B := by
    linarith only [price_eq ha hb,sq_nonneg (A.price B)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hp,add_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
  rcases hx.eq_or_lt with he|he
  · rw [← he,Real.sqrt_zero]
    rw [loss_zero ha hv he.symm] at pr ⊢
    rw [loss,symm] at pr
    unfold loss
    linarith only [pr]
  rcases hy.eq_or_lt with hf|hf
  · rw [← hf,Real.sqrt_zero]
    rw [loss_zero hb hv hf.symm] at pr ⊢
    linarith only [pr]
  let x := √(A.loss V)
  let y := √(B.loss V)
  have xp : 0 < x := Real.sqrt_pos.mpr he
  have yp : 0 < y := Real.sqrt_pos.mpr hf
  have xx : x^2 = A.loss V := Real.sq_sqrt hx
  have yy : y^2 = B.loss V := Real.sq_sqrt hy
  let F := combine y x A B
  have hF : 0 < F.P := add_pos (mul_pos yp ha.1) (mul_pos xp hb.1)
  have eq : F.form V = (x+y)*(2+x*y) := by
    have h₁ : F.form V = y*(A.loss V+2)+x*(B.loss V+2) := by
      unfold F combine loss form
      dsimp only
      ring
    rw [h₁,← xx,← yy]
    ring
  have ht : 4*F.det ≤ (F.form V)^2 := by
    have hz : 0 ≤ F.det := by
      unfold F
      rw [combine_det ha hb]
      have := nonneg ha hb.phys
      positivity
    have h := trace_bound hF (Real.sq_sqrt hz).le hv.phys
    have hh := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,Real.sq_sqrt hz] at hh
    linarith only [hh]
  rw [eq,show F.det = (y+x)^2+y*x*A.loss B from combine_det ha hb y x] at ht
  have hl : 4*A.loss B ≤ (x+y)^2*(4+x*y) := by
    apply le_of_mul_le_mul_left _ (mul_pos xp yp)
    linarith only [ht]
  let z := (x+y)^2/4
  have hz : A.price B ≤ z := by
    have he' : x*y ≤ z := by unfold z; linarith only [sq_nonneg (x-y)]
    have hn : 0 ≤ z := by unfold z; positivity
    have hm := mul_le_mul_of_nonneg_left he' hn
    have hq : A.price B*(A.price B+4) ≤ z*(z+4) := by
      rw [← price_eq ha hb]
      unfold z at hm ⊢
      linarith only [hm,hl]
    by_contra! h
    nlinarith only [h,hq,hn]
  unfold z at hz
  rw [← xx,← yy,Real.sqrt_sq xp.le,Real.sqrt_sq yp.le]
  change (2:ℝ)^2*A.price B ≤ x^2+2*x*y+y^2
  linarith only [hz]

end ModularTime.Gowdy.Cov

import SliceSignedCurlBase

/-! # Two consecutive skew derivatives recover the Hessian minors -/
noncomputable section
namespace ADM.Slice.Signed
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1200000

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {x : W}
    {f g : W → A}

/-- Weighted Hessian in two constant directions. -/
def row (f : W → A) (v w : W) : W → A := f * along v (along w f)

/-- A one-form in u after taking the first skew derivative. -/
def first (f : W → A) (v w u : W) : W → A :=
  along v f * along u (along w f) - along w f * along u (along v f)

theorem row_eval (h : ContDiffAt ℝ 2 f x) (v w : W) :
    row f v w x = f x * fderiv ℝ (fderiv ℝ f) x v w := by
  rw [row,Pi.mul_apply,along_along h]

theorem row_diff (h : ContDiffAt ℝ 3 f x) (v w : W) :
    DifferentiableAt ℝ (row f v w) x :=
  (h.differentiableAt (by norm_num)).mul
    ((along_smooth (along_smooth h (m:=2) (by norm_num) w)
      (m:=1) (by norm_num) v).differentiableAt le_rfl)

theorem first_diff (h : ContDiffAt ℝ 3 f x) (v w u : W) :
    DifferentiableAt ℝ (first f v w u) x := by
  have hd (a : W) : ContDiffAt ℝ 2 (along a f) x :=
    along_smooth h (by norm_num) _
  have he (a b : W) : DifferentiableAt ℝ (along a f * along u (along b f)) x :=
    ((hd a).differentiableAt (by norm_num)).mul
      ((along_smooth (hd b) (m:=1) (by norm_num) u).differentiableAt le_rfl)
  exact (he v w).sub (he w v)

theorem curl_first (h : ContDiffAt ℝ 3 f x) (v w u : W) :
    along v (row f w u) x - along w (row f v u) x = first f v w u x := by
  have h₂ : ContDiffAt ℝ 2 f x := h.of_le (by norm_num)
  rw [row,row,curl_mul (h.differentiableAt (by norm_num))
    (along_smooth h (m:=2) (by norm_num) u),along_symm h₂ w u,along_symm h₂ v u]
  rfl

/-- Any two by two minor, including the diagonal one when a=v and b=w. -/
def minor (f : W → A) (v w a b : W) (x : W) : A :=
  fderiv ℝ (fderiv ℝ f) x a v * fderiv ℝ (fderiv ℝ f) x b w -
    fderiv ℝ (fderiv ℝ f) x b v * fderiv ℝ (fderiv ℝ f) x a w

theorem curl_second (h : ContDiffAt ℝ 3 f x) (v w a b : W) :
    along a (first f v w b) x - along b (first f v w a) x =
      minor f v w a b x + minor f v w a b x := by
  have h₂ : ContDiffAt ℝ 2 f x := h.of_le (by norm_num)
  have hd (i : W) : ContDiffAt ℝ 2 (along i f) x :=
    along_smooth h (by norm_num) _
  have he (i j k : W) : DifferentiableAt ℝ (along i f * along k (along j f)) x :=
    ((hd i).differentiableAt (by norm_num)).mul
      ((along_smooth (hd j) (m:=1) (by norm_num) k).differentiableAt le_rfl)
  have hm (i j : W) := curl_mul ((hd i).differentiableAt (by norm_num)) (hd j) a b
  simp only [along_along h₂] at hm
  rw [first,first,along_sub (he v w b) (he w v b),along_sub (he v w a) (he w v a)]
  unfold minor
  linear_combination hm v w - hm w v

theorem minor_diag (h : ContDiffAt ℝ 2 f x) (v w : W) :
    minor f v w v w x =
      fderiv ℝ (fderiv ℝ f) x v v * fderiv ℝ (fderiv ℝ f) x w w -
      (fderiv ℝ (fderiv ℝ f) x v w)^2 := by
  rw [minor,h.isSymmSndFDerivAt (by simp) w v,pow_two]

#print axioms curl_first
#print axioms curl_second
#print axioms minor_diag
end ADM.Slice.Signed

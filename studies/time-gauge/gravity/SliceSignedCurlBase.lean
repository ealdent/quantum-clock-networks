import SliceFrame

/-! # A two-direction curl identity for products of gradients -/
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

/-- The actual directional derivative, as a function on the ambient space. -/
def along (v : W) (f : W → A) (x : W) : A := fderiv ℝ f x v

theorem along_smooth {n m : WithTop ℕ∞} (h : ContDiffAt ℝ n f x)
    (hm : m + 1 ≤ n) (v : W) : ContDiffAt ℝ m (along v f) x :=
  (h.fderiv_right hm).clm_apply (contDiffAt_const (c:=v))

theorem along_along (h : ContDiffAt ℝ 2 f x) (v w : W) :
    along v (along w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have he := (ContinuousLinearMap.apply ℝ A w).hasFDerivAt.comp x hd.hasFDerivAt
  exact congrArg (fun L : W →L[ℝ] A => L v) he.fderiv

theorem along_symm (h : ContDiffAt ℝ 2 f x) (v w : W) :
    along v (along w f) x = along w (along v f) x := by
  rw [along_along h,along_along h]
  exact h.isSymmSndFDerivAt (by simp) v w

theorem along_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (v : W) : along v (f*g) x = f x * along v g x + g x * along v f x := by
  rw [along,fderiv_mul hf hg]
  rfl

theorem along_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (v : W) : along v (f-g) x = along v f x - along v g x := by
  rw [along,fderiv_sub hf hg]
  rfl

/-- Antisymmetrizing kills the second derivatives of g. -/
theorem curl_mul (hf : DifferentiableAt ℝ f x) (hg : ContDiffAt ℝ 2 g x)
    (v w : W) :
    along v (f * along w g) x - along w (f * along v g) x =
      along v f x * along w g x - along w f x * along v g x := by
  have hd (u : W) : DifferentiableAt ℝ (along u g) x :=
    (along_smooth hg (m:=1) (by norm_num) u).differentiableAt le_rfl
  rw [along_mul hf (hd w),along_mul hf (hd v),along_symm hg v w]
  ring

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B]
theorem along_read (m : A →L[ℝ] B) {F : W → B} (hf : DifferentiableAt ℝ f x)
    (he : ∀ᶠ y in 𝓝 x, F y = m (f y)) (v : W) :
    along v F x = m (along v f x) := by
  have hh : F =ᶠ[𝓝 x] m ∘ f := he
  exact congrArg (fun L : W →L[ℝ] B => L v)
    ((m.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq hh).fderiv

#print axioms curl_mul
#print axioms along_read
end ADM.Slice.Signed

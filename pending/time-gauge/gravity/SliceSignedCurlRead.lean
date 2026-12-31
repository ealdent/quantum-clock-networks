import SliceSignedCurlMinor

/-! # Passing every Hessian minor through a continuous linear readout -/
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

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B]
    {m : A →L[ℝ] B} {F : W → B}

def HessianLaw (m : A →L[ℝ] B) (f : W → A) (F : W → B) (x : W) : Prop :=
  ∀ v w : W, F x * fderiv ℝ (fderiv ℝ F) x v w =
    m (f x * fderiv ℝ (fderiv ℝ f) x v w)

theorem first_read (hf : ContDiffAt ℝ 3 f x) (hF : ContDiffAt ℝ 3 F x)
    (hl : ∀ᶠ y in 𝓝 x, HessianLaw m f F y) (v w u : W) :
    first F v w u x = m (first f v w u x) := by
  have hq (a b : W) : ∀ᶠ y in 𝓝 x, row F a b y = m (row f a b y) := by
    filter_upwards [hl,hf.eventually (by simp),hF.eventually (by simp)] with y hy hd hD
    rw [row_eval (hD.of_le (by norm_num) : ContDiffAt ℝ 2 F y),
      row_eval (hd.of_le (by norm_num) : ContDiffAt ℝ 2 f y)]
    exact hy a b
  rw [← curl_first hF,← curl_first hf,map_sub,
    along_read m (row_diff hf w u) (hq w u),along_read m (row_diff hf v u) (hq v u)]

/-- The determinant identity for arbitrary mixed minors of the Hessian.
The row equation is required on a neighborhood. A pointwise equation at x
alone would not justify differentiating twice. -/
theorem minor_read (hf : ContDiffAt ℝ 3 f x) (hF : ContDiffAt ℝ 3 F x)
    (hl : ∀ᶠ y in 𝓝 x, HessianLaw m f F y) (v w a b : W) :
    minor F v w a b x = m (minor f v w a b x) := by
  have hq (u : W) : ∀ᶠ y in 𝓝 x, first F v w u y = m (first f v w u y) := by
    filter_upwards [hl.eventually_nhds,hf.eventually (by simp),hF.eventually (by simp)]
      with y hy hd hD
    exact first_read hd hD hy v w u
  rw [← smul_right_inj (by norm_num : (2:ℝ) ≠ 0),two_smul ℝ,two_smul ℝ,← map_add,← curl_second hf,← curl_second hF,map_sub,
    along_read m (first_diff hf v w b) (hq b),along_read m (first_diff hf v w a) (hq a)]

/-- Saint-Venant compatibility for a measured Hessian. The two functions
can even be specified independently if their product rows agree. -/
theorem determinant_read (hf : ContDiffAt ℝ 3 f x) (hF : ContDiffAt ℝ 3 F x)
    (hl : ∀ᶠ y in 𝓝 x, HessianLaw m f F y) (v w : W) :
    fderiv ℝ (fderiv ℝ F) x v v * fderiv ℝ (fderiv ℝ F) x w w -
      (fderiv ℝ (fderiv ℝ F) x v w)^2 =
    m (fderiv ℝ (fderiv ℝ f) x v v * fderiv ℝ (fderiv ℝ f) x w w -
      (fderiv ℝ (fderiv ℝ f) x v w)^2) := by
  have he := minor_read hf hF hl v w v w
  rwa [minor_diag (hF.of_le (by norm_num)),minor_diag (hf.of_le (by norm_num))] at he

#print axioms first_read
#print axioms minor_read
#print axioms determinant_read
end ADM.Slice.Signed

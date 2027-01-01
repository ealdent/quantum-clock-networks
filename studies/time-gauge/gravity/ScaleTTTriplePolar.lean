import BargmannPerm

/-! # Polarization of three complex combinations of real directional derivatives -/
noncomputable section
namespace ADM.Quantum.ScaleTT.Triple
open Filter
open scoped ContDiff Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (v w : E) {f : E → ℂ} {x : E}

/-- The operator ∂ᵥ + i ∂𝓌 uses only real Fréchet derivatives. -/
def dir (f : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ f x v + Complex.I * fderiv ℝ f x w

private def evalPair : (E →L[ℝ] ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.apply ℝ ℂ v + Complex.I • ContinuousLinearMap.apply ℝ ℂ w

theorem dir_regular {m n : WithTop ℕ∞} (h : ContDiffAt ℝ n f x) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (dir v w f) x :=
  (evalPair v w).contDiff.contDiffAt.comp x (h.fderiv_right hm)

theorem fderiv_dir (h : ContDiffAt ℝ 2 f x) (a : E) :
    fderiv ℝ (dir v w f) x a =
    fderiv ℝ (fderiv ℝ f) x a v + Complex.I * fderiv ℝ (fderiv ℝ f) x a w := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := h.fderiv_right (by norm_num)
  have he := (evalPair v w).hasFDerivAt.comp x (hd.differentiableAt le_rfl).hasFDerivAt
  change fderiv ℝ (evalPair v w ∘ fderiv ℝ f) x a = _
  rw [he.fderiv]
  rfl

theorem fderiv₂_dir (h : ContDiffAt ℝ 3 f x) (a b : E) :
    fderiv ℝ (fderiv ℝ (dir v w f)) x a b =
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b v +
      Complex.I * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b w := by
  let P := ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℂ) ℂ (evalPair v w)
  have h₂ : ContDiffAt ℝ 2 f x := h.of_le (by norm_num)
  have he : fderiv ℝ (dir v w f) =ᶠ[𝓝 x] P ∘ fderiv ℝ (fderiv ℝ f) := by
    filter_upwards [h₂.eventually (by simp)] with y hy
    exact ContinuousLinearMap.ext (fderiv_dir v w hy)
  have hd : ContDiffAt ℝ 2 (fderiv ℝ f) x := h.fderiv_right (by norm_num)
  have hdd : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x := hd.fderiv_right (by norm_num)
  rw [he.fderiv_eq,(P.hasFDerivAt.comp x (hdd.differentiableAt le_rfl).hasFDerivAt).fderiv]
  rfl

/-- Diagonal of the third real Fréchet derivative. -/
def diagonal (f : E → ℂ) (x v : E) : ℂ :=
  fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v v v

/-- The four real rays suffice even for a complex-valued function.
Expansion uses trilinearity, without any permutation of mixed derivatives. -/
theorem polarize (h : ContDiffAt ℝ 3 f x) :
    dir v w (dir v w (dir v w f)) x =
      2 * diagonal f x v - (diagonal f x (v+w) + diagonal f x (v-w)) / 2 +
      Complex.I * ((diagonal f x (v+w) - diagonal f x (v-w)) / 2 - 2 * diagonal f x w) := by
  have hd : ContDiffAt ℝ 2 (dir v w f) x := dir_regular v w h (by norm_num)
  rw [dir,fderiv_dir v w hd,fderiv_dir v w hd]
  simp only [fderiv₂_dir v w h,diagonal,map_add,map_sub,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply]
  simp only [mul_add,← mul_assoc,Complex.I_mul_I,neg_one_mul]
  ring

#print axioms dir_regular
#print axioms fderiv_dir
#print axioms fderiv₂_dir
#print axioms polarize
end ADM.Quantum.ScaleTT.Triple

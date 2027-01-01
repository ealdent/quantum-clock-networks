import GowdyMode
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Coordinate regularity on the positive half-plane -/
noncomputable section
namespace ADM.Gowdy
open Set Filter
open scoped Topology ContDiff
set_option maxHeartbeats 800000

/-- A local joint C² hypothesis implies all six coordinate derivative
statements and the equality of mixed derivatives in the reduced system. -/
theorem regular_of_c2 {f : Field}
    (hf : ∀ p : ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ 2 f p) : Regular f := by
  have t (p : ℝ × ℝ) (hp : 0 < p.1) :
      HasDerivAt (fun s => f (s,p.2)) (fderiv ℝ f p (1,0)) p.1 :=
    ((hf p hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have x (p : ℝ × ℝ) (hp : 0 < p.1) :
      HasDerivAt (fun s => f (p.1,s)) (fderiv ℝ f p (0,1)) p.2 :=
    ((hf p hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have d (p : ℝ × ℝ) (hp : 0 < p.1) :=
    (((hf p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have t2 (u : ℝ × ℝ) (G : Field) (he : ∀ p : ℝ × ℝ, 0 < p.1 → G p = fderiv ℝ f p u)
      (p : ℝ × ℝ) (hp : 0 < p.1) :
      HasDerivAt (fun s => G (s,p.2)) (fderiv ℝ (fderiv ℝ f) p (1,0) u) p.1 := by
    have ht := ((d p hp).clm_apply (hasFDerivAt_const u p)).comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
    have h : HasDerivAt (fun s => fderiv ℝ f (s,p.2) u)
        (fderiv ℝ (fderiv ℝ f) p (1,0) u) p.1 := by simpa [Function.comp_def] using ht
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with s hs
    exact he (s,p.2) hs
  have x2 (u : ℝ × ℝ) (G : Field) (he : ∀ p : ℝ × ℝ, 0 < p.1 → G p = fderiv ℝ f p u)
      (p : ℝ × ℝ) (hp : 0 < p.1) :
      HasDerivAt (fun s => G (p.1,s)) (fderiv ℝ (fderiv ℝ f) p (0,1) u) p.2 := by
    have hx := ((d p hp).clm_apply (hasFDerivAt_const u p)).comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    have h : HasDerivAt (fun s => fderiv ℝ f (p.1,s) u)
        (fderiv ℝ (fderiv ℝ f) p (0,1) u) p.2 := by simpa [Function.comp_def] using hx
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => he (p.1,s) hp)
  have tt := t2 (1,0) (dt f) (fun p hp => (t p hp).deriv)
  have tx := t2 (0,1) (dx f) (fun p hp => (x p hp).deriv)
  have xt := x2 (1,0) (dt f) (fun p hp => (t p hp).deriv)
  have xx := x2 (0,1) (dx f) (fun p hp => (x p hp).deriv)
  refine ⟨fun p hp => (t p hp).differentiableAt.hasDerivAt,
    fun p hp => (x p hp).differentiableAt.hasDerivAt,
    fun p hp => (tt p hp).differentiableAt.hasDerivAt,
    fun p hp => (tx p hp).differentiableAt.hasDerivAt,
    fun p hp => (xt p hp).differentiableAt.hasDerivAt,
    fun p hp => (xx p hp).differentiableAt.hasDerivAt, fun p hp => ?_⟩
  exact (tx p hp).deriv.trans (((hf p hp).isSymmSndFDerivAt (by simp) _ _).trans
    (xt p hp).deriv.symm)

#print axioms regular_of_c2
end ADM.Gowdy

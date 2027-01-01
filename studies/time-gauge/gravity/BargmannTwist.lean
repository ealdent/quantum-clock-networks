import BargmannAlgebra

/-! # Covariance under arbitrary diagonal complex-linear maps -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 120000

variable {ι : Type}

open ContinuousLinearMap

def twistCLM (a : ι → ℂ) : Phase ι →L[ℝ] Phase ι :=
  (fst ℝ ℝ (ι → ℂ)).prod (ContinuousLinearMap.pi fun i =>
    (a i) • ((proj (φ:=fun _ : ι => ℂ) i).comp (snd ℝ ℝ (ι → ℂ))))

theorem twistCLM_apply (a : ι → ℂ) (y : Phase ι) : twistCLM a y = twist a y := rfl

theorem twist_cont (a : ι → ℂ) : Continuous (twist a) := (twistCLM a).continuous

theorem twist_axis [DecidableEq ι] (a : ι → ℂ) (i : ι) (b : ℂ) :
    twistCLM a (0,Pi.single i b) =
    (a i*b).re • ((0,Pi.single i 1) : Phase ι) +
    (a i*b).im • ((0,Pi.single i Complex.I) : Phase ι) := by
  rw [twistCLM_apply]
  apply Prod.ext
  · simp [twist]
  · funext j
    by_cases h : j = i
    · subst j
      simpa only [twist,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
        Pi.single_eq_same,Complex.real_smul,mul_one] using (Complex.re_add_im (a i * b)).symm
    · simp [twist,Pi.single_eq_of_ne h]

private theorem phase_algebra (b : Bool) (a r s : ℂ) :
    ((a.re:ℂ) * r + (a.im:ℂ) * s + (if b then Complex.I else -Complex.I) *
      (-(a.im:ℂ) * r + (a.re:ℂ) * s)) / 2 =
    (if b then conj a else a) * ((r + (if b then Complex.I else -Complex.I) * s) / 2) := by
  rw [← mul_div_assoc]
  congr 1
  cases b <;> apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;> ring

variable [Fintype ι]

theorem twist_smooth (a : ι → ℂ) : ContDiff ℝ ∞ (twist a) := (twistCLM a).contDiff

variable [DecidableEq ι] {x : Phase ι} {f : Phase ι → ℂ}

theorem D_twist (a : ι → ℂ) (l : Label ι) (h : DifferentiableAt ℝ f (twist a x)) :
    D l (f ∘ twist a) x = (if l.2 then conj (a l.1) else a l.1) * D l f (twist a x) := by
  have he : HasFDerivAt (f ∘ twist a)
      ((fderiv ℝ f (twist a x)).comp (twistCLM a)) x :=
    h.hasFDerivAt.comp x (twistCLM a).hasFDerivAt
  rw [D,he.fderiv]
  simp only [D,ContinuousLinearMap.comp_apply,twist_axis,map_add,map_smul,Complex.real_smul,
    mul_one,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_neg]
  exact phase_algebra _ _ _ _

theorem jet_twist_fin (a : ι → ℂ) (w : List (Label ι))
    (h : ContDiffAt ℝ w.length f (twist a x)) :
    jet w (f ∘ twist a) x = char a w * jet w f (twist a x) := by
  induction w generalizing x with
  | nil => simp
  | cons l w ih =>
    have he : jet w (f ∘ twist a) =ᶠ[𝓝 x]
        (fun y => char a w * (jet w f ∘ twist a) y) := by
      filter_upwards [(twist_cont a).continuousAt.eventually (h.eventually (by simp))]
        with y hy
      exact ih (hy.of_le (Nat.cast_le.mpr (by simp)))
    have hh := jet_deriv w h
    have hh' : DifferentiableAt ℝ (jet w f ∘ twist a) x :=
      hh.comp x (twistCLM a).differentiableAt
    rw [jet_cons,jet_cons,(D_congr l he).eq_of_nhds,D_const_mul l _ hh',D_twist a l hh,
      char_cons]
    ring

theorem jet_twist (a : ι → ℂ) (w : List (Label ι)) (h : ContDiffAt ℝ ∞ f (twist a x)) :
    jet w (f ∘ twist a) x = char a w * jet w f (twist a x) :=
  jet_twist_fin a w (contDiffAt_infty.mp h _)

#print axioms D_twist
#print axioms jet_twist_fin
#print axioms jet_twist
end ADM.Quantum.Bargmann

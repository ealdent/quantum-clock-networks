import SliceFrame

/-! # Interchange of parameter and spatial derivatives of a smooth embedding plot -/

noncomputable section
namespace ADM.Slice

open Filter
open scoped Topology ContDiff

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The spatial derivative remains jointly smooth in the parameter and spatial point. -/
theorem smooth_fderiv {Y : P → E → F} {p : P} {x : E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry Y) (p,x)) :
    ContDiffAt ℝ ∞ (fun a : P × E => fderiv ℝ (Y a.1) a.2) (p,x) := by
  refine ContDiffAt.fderiv (n := ∞) (f := fun a : P × E => Y a.1) (g := Prod.snd)
    ?_ contDiffAt_snd (by simp)
  exact h.comp ((p,x), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)

theorem smooth_fderiv_param {Y : P → E → F} {p : P} {x : E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry Y) (p,x)) :
    ContDiffAt ℝ ∞ (fun q => fderiv ℝ (Y q) x) p :=
  ContDiffAt.fderiv (f := Y) (g := fun _ => x) h contDiffAt_const (by simp)

theorem smooth_deriv {Y : P → ℝ → F} {p : P} {r : ℝ}
    (h : ContDiffAt ℝ ∞ (Function.uncurry Y) (p,r)) :
    ContDiffAt ℝ ∞ (fun a : P × ℝ => deriv (Y a.1) a.2) (p,r) :=
  (smooth_fderiv h).clm_apply (contDiffAt_const (c := (1:ℝ)))

theorem smooth_deriv_param {Y : P → ℝ → F} {p : P} {r : ℝ}
    (h : ContDiffAt ℝ ∞ (Function.uncurry Y) (p,r)) :
    ContDiffAt ℝ ∞ (fun q => deriv (Y q) r) p :=
  (smooth_fderiv_param h).clm_apply (contDiffAt_const (c := (1:ℝ)))

private theorem eval_deriv {Y : ℝ → E →L[ℝ] F} {r : ℝ}
    (h : DifferentiableAt ℝ Y r) (v : E) :
    deriv (fun s => Y s v) r = deriv Y r v :=
  ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt r h.hasDerivAt).deriv

/-- Symmetry of the joint Hessian gives a mixed derivative identity in operator norm.
Only two continuous derivatives at the base point are needed. -/
theorem mixed_two {H : ℝ → E → F} {r : ℝ} {x : E}
    (h : ContDiffAt ℝ 2 (Function.uncurry H) (r,x)) :
    deriv (fun s => fderiv ℝ (H s) x) r =
      fderiv ℝ (fun y => deriv (fun s => H s y) r) x := by
  let G := Function.uncurry H
  have hG : ∀ᶠ a in 𝓝 (r,x), DifferentiableAt ℝ G a :=
    (h.eventually (by simp)).mono fun _ ha => ha.differentiableAt (by norm_num)
  have hD : DifferentiableAt ℝ (fderiv ℝ G) (r,x) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hY : DifferentiableAt ℝ (fun s => fderiv ℝ (H s) x) r :=
    (ContDiffAt.fderiv (f := H) (g := fun _ => x) h
      (contDiffAt_const (n := 1)) (by norm_num)).differentiableAt le_rfl
  ext v
  rw [← eval_deriv hY v]
  have ht : Tendsto (fun s : ℝ => (s,x)) (𝓝 r) (𝓝 (r,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hx : Tendsto (fun y : E => (r,y)) (𝓝 x) (𝓝 (r,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have eqL : (fun s => fderiv ℝ (H s) x v) =ᶠ[𝓝 r]
      (fun s => fderiv ℝ G (s,x) (0,v)) := by
    filter_upwards [ht.eventually hG] with s hs
    exact congrArg (fun L : E →L[ℝ] F => L v) (hs.hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id x))).fderiv
  have eqR : (fun y => deriv (fun s => H s y) r) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ G (r,y) (1,0)) := by
    filter_upwards [hx.eventually hG] with y hy
    exact (hy.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r y))).deriv
  have eL := (ContinuousLinearMap.apply ℝ F ((0 : ℝ), v)).hasFDerivAt.comp_hasDerivAt r
    (hD.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r x)))
  have eR := (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : E))).hasFDerivAt.comp x
    (hD.hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) r x).prodMk (hasFDerivAt_id x)))
  rw [(eL.congr_of_eventuallyEq eqL).deriv, (eR.congr_of_eventuallyEq eqR).fderiv]
  exact h.isSymmSndFDerivAt (by simp) (1,0) (0,v)

theorem mixed {H : ℝ → E → F} {r : ℝ} {x : E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry H) (r,x)) :
    deriv (fun s => fderiv ℝ (H s) x) r =
      fderiv ℝ (fun y => deriv (fun s => H s y) r) x :=
  mixed_two (by simpa using (contDiffAt_infty.mp h 2))

theorem swap {H : ℝ → ℝ → F} {r s : ℝ}
    (h : ContDiffAt ℝ ∞ (Function.uncurry H) (r,s)) :
    deriv (fun u => deriv (H u) s) r =
      deriv (fun v => deriv (fun u => H u v) r) s := by
  change deriv (fun u => fderiv ℝ (H u) s 1) r = _
  rw [eval_deriv ((smooth_fderiv_param h).differentiableAt (by simp)) (1 : ℝ), mixed h]
  rfl

#print axioms smooth_fderiv
#print axioms smooth_fderiv_param
#print axioms smooth_deriv
#print axioms smooth_deriv_param
#print axioms mixed_two
#print axioms mixed
#print axioms swap

end ADM.Slice

import Variation
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# From joint regularity to a periodic first variation

Strict differentiability at (0,x) compares (t,y) with (0,y) as both
approach (0,x). Their distance is exactly |t|, even when y moves.
-/

noncomputable section
namespace TorusSpace
open Filter Asymptotics
open scoped ContDiff Topology

private theorem time_derivative {G : ℝ × Point → ℝ} {x : Point}
    (h : DifferentiableAt ℝ G (0,x)) :
    HasDerivAt (fun t => G (t,x)) (fderiv ℝ G (0,x) (1,0)) 0 :=
  h.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))

/-- A prescribed periodic derivative needs only joint C¹ regularity along the slice. -/
theorem variation_of_contDiffAt {F : ℝ → R} {f : R}
    (h : ∀ x : Point, ContDiffAt ℝ 1 (fun y : ℝ × Point => eval y.2 (F y.1)) (0,x))
    (hf : ∀ x, HasDerivAt (fun t => eval x (F t)) (eval x f) 0) : Variation F f := by
  intro x
  let G := fun y : ℝ × Point => eval y.2 (F y.1)
  let L := fderiv ℝ G (0,x)
  have hL : HasStrictFDerivAt G L (0,x) := (h x).hasStrictFDerivAt le_rfl
  have he : L (1,0) = eval x f := (time_derivative hL.differentiableAt).unique (hf x)
  have pair : ContinuousAt (fun y : ℝ × Point => (y, ((0 : ℝ), y.2))) (0,x) := by
    fun_prop
  have diff (y : ℝ × Point) : y - (0,y.2) = y.1 • ((1,0) : ℝ × Point) := by
    ext <;> simp
  have err : (fun y : ℝ × Point => G y - G (0,y.2) - y.1 * eval x f)
      =o[𝓝 (0,x)] fun y => y.1 := by
    apply IsLittleO.of_norm_right
    have b := (hL.isLittleO.comp_tendsto pair.tendsto).norm_right
    simp only [Function.comp_def, diff, map_smul, he, smul_eq_mul, norm_smul] at b
    simpa [Prod.norm_def] using b
  have off := err.tendsto_div_nhds_zero.add_const (eval x f)
  rw [zero_add] at off
  rw [ContinuousAt]
  simp only [secant_zero]
  refine (Tendsto.if' (p := fun y => y.1 = 0) (Variation.fixed f x).tendsto off).congr' ?_
  filter_upwards with y
  by_cases hy : y.1 = 0
  · simp [hy]
  · rw [if_neg hy, secant_eval _ _ _ hy, sub_div, mul_div_cancel_left₀ _ hy, sub_add_cancel]

/-- Joint smoothness along the central slice supplies a smooth periodic time derivative. -/
theorem exists_variation_of_contDiffAt (F : ℝ → R)
    (h : ∀ x : Point, ContDiffAt ℝ ∞ (fun y : ℝ × Point => eval y.2 (F y.1)) (0,x)) :
    ∃ f : R, Variation F f := by
  let G := fun y : ℝ × Point => eval y.2 (F y.1)
  let g := fun x : Point => fderiv ℝ G (0,x) (1,0)
  have hd (x : Point) : HasDerivAt (fun t => eval x (F t)) (g x) 0 :=
    time_derivative ((h x).differentiableAt (by simp))
  have hs : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have d : ContDiffAt ℝ ∞ (fderiv ℝ G) (0,x) := (h x).fderiv_right (by simp)
    have e : ContDiffAt ℝ ∞ (fun z : Point => ((0 : ℝ),z)) x := by fun_prop
    exact (d.comp x e).clm_apply contDiffAt_const
  have hp (i : Fin 3) : Function.Periodic g ((2 * Real.pi) • axis i) := by
    intro x
    rw [← (hd _).deriv, ← (hd x).deriv]
    exact congrArg (fun a : ℝ → ℝ => deriv a 0) (funext fun t => periodic (F t) i x)
  exact ⟨⟨g,hs,hp⟩, variation_of_contDiffAt (fun x => (h x).of_le (by simp)) hd⟩

#print axioms variation_of_contDiffAt
#print axioms exists_variation_of_contDiffAt
#print axioms Variation.pointwise
end TorusSpace

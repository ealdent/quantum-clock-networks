import TorusOrbitEnergyStaticScale

/-! # The exact time derivative along a static anisotropic reference -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusAtlas (weaken_apply weakCoord_apply)
open LatticeAtlas (lighter lighter_apply)
variable {L : ℝ}
variable {E W : ℝ}

theorem rescale_derivative (A B C V : ℝ) :
    HasDerivAt (fun t : ℝ =>
      exp (-t) * (A + 2*(exp (-t)-1)*B + (exp (-t)-1)^2*C) +
      (exp t-exp (-t))*V) (-A - 2*B + 2*V) 0 := by
  have h₁ := (hasDerivAt_id' (0:ℝ)).neg.exp
  have h₂ := (hasDerivAt_id' (0:ℝ)).exp
  have h := h₁.mul (((((h₁.sub_const 1).const_mul 2).mul_const B).const_add A).add
    (((h₁.sub_const 1).pow 2).mul_const C))
  convert h.add ((h₂.sub h₁).mul_const V) using 1
  simp
  ring

theorem static_hessian_deriv (M : Margin u a e) (S : StaticScaling u a e)
    (hr : |r-s| ≤ a/2) (x p : Coord) :
    HasDerivAt (fun t : ℝ => staticHessian u e (r+t) x p)
      (-staticHessian u e r x p -
        2 * fderiv ℝ (fderiv ℝ u.H) (staticState r e) (0,x,p) (0,0,p) +
        2 * curvatureAt S r x) 0 := by
  have ha := M.pos
  have hr' : |r-s| ≤ a := by linarith
  refine (rescale_derivative _ _ (staticHessian u e r 0 p) _).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < a/2 by positivity)] with t ht
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at ht
  have hh : |r+t-s| ≤ a := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hr
    rw [abs_le]
    constructor <;> linarith
  change staticHessian u e (r+t) x p = _
  rw [static_rescale S hr' hh,← static_expand M hr' x p 0 p,
    smul_zero,add_zero,show p + (exp (-t)-1) • p = exp (-t) • p by
      calc
        _ = (1:ℝ) • p + (exp (-t)-1) • p := by rw [one_smul]
        _ = _ := by rw [← add_smul,show 1 + (exp (-t) - 1) = exp (-t) by ring]]

theorem time_advance (ha : 0 < a) (hr : |r-s| ≤ a/2) :
    ∀ᶠ t : ℝ in 𝓝 0, |r+t-s| ≤ a := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < a/2 by positivity)] with t ht
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at ht
  obtain ⟨h₁,h₂⟩ := abs_le.mp hr
  rw [abs_le]
  constructor <;> linarith

theorem static_partial (M : Margin u a e) (S : StaticScaling u a e)
    (hd : d ∈ domain s a) (hr : |d.1-s| ≤ a/2) :
    partialTime (staticEnergy u e) (weaken d) =
       -staticHessian u e d.1 (perturb e d).2.1 d.2.2 -
       2 * staticA u e d (0,0,d.2.2) + 2 * curvatureAt S d.1 (perturb e d).2.1 := by
  have ht : HasDerivAt (fun t : ℝ => weaken (d.1+t,d.2)) unitTime 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_add d.1).prodMk (hasDerivAt_const (0:ℝ) (weaken d).2)
  have h₁ := ((static_smooth M (mem_compactSet hd)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
  have h₂ := static_hessian_deriv M S hr (perturb e d).2.1 d.2.2
  refine h₁.unique (((h₂.add_const (modalMass (thin (perturb e d).2.1))).add_const
    (modalMass (thin d.2.2))).congr_of_eventuallyEq ?_)
  filter_upwards [time_advance M.pos hr] with t h
  exact static_formula M (d:=(d.1+t,d.2)) (domain_iff.mpr ⟨h,(domain_iff.mp hd).2⟩)

#print axioms rescale_derivative
#print axioms static_hessian_deriv
#print axioms static_partial
end ADM.Quantum.Osgood

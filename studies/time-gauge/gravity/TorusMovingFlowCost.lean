import TorusMovingFlowSegment

/-! # A single smooth comparison observable on the weak compact chart -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E K : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : Input} {γ : ℝ → Input}

/-- The evolving reference is evaluated at the clock coordinate of the test point. -/
def detector (u : Atlas s c) (T ε : ℝ) (γ : ℝ → Input) (d : Input) : ℝ :=
  let z := extendPath T ε γ (d.1-s)
  exp (-d.1) * (u.hw d - u.hw (weaken z) - fderiv ℝ u.hw (weaken z) (d-weaken z))
    + shearGap d z

theorem pullback_deriv (hz : Ball s u.t z) :
    fderiv ℝ u.H z = (fderiv ℝ u.hw (weaken z)).comp weaken := by
  change fderiv ℝ (u.hw ∘ weaken) z = _
  rw [fderiv_comp z (u.analytic_hw hz.relaxed).differentiableAt weaken.differentiableAt,
    weaken.fderiv]


namespace Segment
variable (q : Segment u a T ε γ)
include q

theorem detector_eval (d : Input) :
    detector u T ε γ (weaken d) =
      exp (-d.1) * gap u d (extendPath T ε γ (d.1-s)) +
        shearGap d (extendPath T ε γ (d.1-s)) := by
  rw [gap,pullback_deriv (q.ext_inside _),ContinuousLinearMap.comp_apply,map_sub]
  rfl

theorem detector_at (ht : |t| ≤ T) (hs : d.1 = s+t) :
    detector u T ε γ (weaken d) = energy u d (γ t) := by
  rw [q.detector_eval d,energy,hs,add_sub_cancel_left,(q.agrees ht).eq_of_nhds,q.scale_at ht]

theorem detector_smooth (w : Window u a) (hd : d ∈ compactSet s a) :
    ContDiffAt ℝ 2 (detector u T ε γ) d := by
  have hh := (w.analytic d hd).contDiffAt (n:=2)
  have hg := q.extension.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have hz : ContDiffAt ℝ 2 (fun y : Input => extendPath T ε γ (y.1-s)) d :=
    hg.contDiffAt.comp d (contDiffAt_fst.sub contDiffAt_const)
  have hw := weaken.contDiff.contDiffAt.comp d hz
  have ha := (u.analytic_hw (q.ext_inside (d.1-s)).relaxed).contDiffAt (n:=3)
  have hv := (ha.fderiv_right (m:=2) (by norm_num)).comp d hw
  have hb := (ha.of_le (show (2:WithTop ℕ∞) ≤ 3 by norm_num)).comp d hw
  have h := (hh.sub hb).sub (hv.clm_apply (contDiffAt_id.sub hw))
  have hl : ContDiffAt ℝ 2 (fun y : Input => exp (-y.1)) d := by fun_prop
  exact (hl.mul h).add (show ContDiffAt ℝ 2
    (fun y : Input => shearGap y (extendPath T ε γ (y.1-s))) d by
      unfold shearGap qGap pGap
      fun_prop)

theorem range (w : Window u a) :
    ∃ D ≥ 1, ∀ d ∈ domain s a, detector u T ε γ (weaken d) ≤ D / exp 1 := by
  obtain ⟨J,hJ⟩ := (compact s a).exists_bound_of_continuousOn
    (show ContinuousOn (detector u T ε γ) (compactSet s a) from
      fun y hy => (q.detector_smooth w hy).continuousAt.continuousWithinAt)
  refine ⟨(|J|+1)*exp 1, one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (abs_nonneg _))
    (Real.one_le_exp zero_le_one),fun d hd => ?_⟩
  rw [mul_div_cancel_right₀ _ (Real.exp_pos 1).ne']
  exact (le_abs_self _).trans ((hJ _ (mem_compactSet hd)).trans
    ((le_abs_self J).trans (le_add_of_nonneg_right zero_le_one)))

#print axioms detector_eval
#print axioms detector_at
#print axioms detector_smooth
#print axioms range

end Segment
end ADM.Quantum.Motion.Moving

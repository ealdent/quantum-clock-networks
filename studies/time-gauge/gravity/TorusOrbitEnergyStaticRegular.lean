import TorusOrbitEnergyStaticBlock

/-! # The spatial jet meets the uniform semiclassical symbol hypotheses -/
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

theorem static_range (M : Margin u a e) :
    ∃ D ≥ 1, ∀ d ∈ domain s a, Estatic u e d ≤ D / exp 1 := by
  obtain ⟨J,hJ⟩ := (compact s a).exists_bound_of_continuousOn
    (show ContinuousOn (staticEnergy u e) (compactSet s a) from
      fun y hy => (static_smooth M hy).continuousAt.continuousWithinAt)
  have he : 1 ≤ exp 1 := Real.one_le_exp zero_le_one
  refine ⟨(|J|+1)*exp 1, one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (abs_nonneg _)) he,
    fun d hd => ?_⟩
  rw [mul_div_cancel_right₀ _ (Real.exp_pos 1).ne']
  exact (le_abs_self _).trans ((hJ _ (mem_compactSet hd)).trans
    ((le_abs_self J).trans (le_add_of_nonneg_right zero_le_one)))

theorem static_regular (M : Margin u a e) (h : StaticBounds u a e L) :
    RegularError s a (staticEnergy u e) := by
  obtain ⟨D,_,hE⟩ := static_range M
  have hl := h.pos
  let B := (8+16*L)*Real.sqrt (D / exp 1)
  refine ⟨fun _ hy => static_smooth M hy,2,B,by unfold B; positivity,fun y hy i k => ?_⟩
  have hh (v : ChartState) (hv : ∀ d, |staticJet u e d v| ≤ magBand (staticJet u e d) (.inr i)) :
      |energyJet (staticEnergy u e) y v| ≤ B * siteFreq i ^ 2 := by
    have hc : ContinuousAt (fun z => |energyJet (staticEnergy u e) z v|) y :=
      (((static_smooth M hy).fderiv_right (m:=1) (by norm_num)).continuousAt.clm_apply
        (continuousAt_const (y:=weaken v))).abs
    refine ContinuousWithinAt.closure_le hy hc.continuousWithinAt
      continuousWithinAt_const ?_
    rintro _ ⟨d,hd,rfl⟩
    refine ((hv d).trans (jet_mag M h hd _)).trans ?_
    rw [bandFreq,mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hE _ hd)) (by positivity)) (sq_nonneg _)
  exact ⟨hh _ (fun d => (test_le_mag (staticJet u e d) (.inr i) k).1),
    hh _ (fun d => (test_le_mag (staticJet u e d) (.inr i) k).2)⟩

#print axioms static_range
#print axioms static_regular
end ADM.Quantum.Osgood

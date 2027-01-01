import TorusOrbitEnergyStaticVelocity

/-! # Logarithmic control of the metric time variation -/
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

def staticTimePrice (a L : ℝ) := 1 + 2*Real.sqrt (kineticPrice a L) + 2*scalePrice a

theorem staticTimePrice_pos (ha : 0 < a) (L : ℝ) : 0 < staticTimePrice a L := by
  have := scalePrice_pos ha
  unfold staticTimePrice
  positivity

theorem static_time_bound (M : Margin u a e) (S : StaticScaling u a e)
    (h : StaticBounds u a e L) (hd : d ∈ domain s a) (hr : |d.1-s| ≤ a/2)
    (hD : 1 ≤ D) (hu : Estatic u e d ≤ D/exp 1) :
    |partialTime (staticEnergy u e) (weaken d)| ≤
      staticTimePrice a L * phi D (Estatic u e d) := by
  have hA := (E_decomp M h hd).1.trans (cost_phi (E_pos M h hd) hu)
  have hB := static_cross M h hd hD hu
  have hV := (static_curvature_le M S h hr (perturb e d).2.1 d.2.2).trans
    (mul_le_mul_of_nonneg_left hA (scalePrice_pos M.pos).le)
  rw [static_partial M S hd hr,staticTimePrice]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
  rw [abs_neg,abs_of_nonneg (h.nonneg (domain_iff.mp hd).1 _ _),
    abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hA,hB,hV]

#print axioms static_time_bound
end ADM.Quantum.Osgood

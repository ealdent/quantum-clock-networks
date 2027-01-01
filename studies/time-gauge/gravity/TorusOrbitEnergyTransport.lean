import TorusOrbitEnergyGraph

/-! # The clipped point estimate without a smooth-minimum hypothesis -/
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
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a}
  {d y z : ChartState} {x p : Slots} {L M : Differential} {i : Site} {b : Band}

theorem vacuum_transport (w : Window u a) (hB : 0 ≤ B) (h : RateRemainder u a B)
    (hj : ClipBound a J) (ht : |t| ≤ a) (x p : Slots) :
    |flowError u a vacuumEnergy (world s t w.pos x p) x p| ≤
      (4 + J^2 * finitePrice c s a B) * vacuumEnergy (weaken (world s t w.pos x p)) := by
  let d := world s t w.pos x p
  have hd : d ∈ domain s a := TorusAtlas.Clip.domain_bound w.pos
    (show |s+t-s| ≤ a from by simpa only [add_sub_cancel_left] using ht) _ _
  have he : ‖(0 : Coord)‖ ≤ a/4 := by rw [norm_zero]; exact div_nonneg w.pos.le (by norm_num)
  have hm (b : Band) : momBand (vacuumJet d - inverseClock c d.1 • oscillatorJet c d) b = 0 := by
    rw [oscillator_split u.branch,momBand,massJet_momentum,massJet_momentum]
    simp
  have hz : Summable (waveDar a 0 0 (vacuumJet d) 0) := by
    rw [show waveDar a 0 0 (vacuumJet d) 0 = (fun _ => 0) by funext i; simp [waveDar,dar]]
    exact summable_zero
  have hf := hj.infinite w.pos he he s t x p hm
    ((vacuum_regular s w.pos).summable w hd (mem_compactSet hd) x p)
    hz (vacuum_section_cost u.branch hB h hd _)
  have ho : fullDar a 0 0 (vacuumJet d) 0 = 0 := by
    simp [fullDar,waveDar,shearDar,dar]
  rw [ho,sub_zero] at hf
  rw [flowError,add_mul,mul_assoc (J^2)]
  exact (abs_add_le _ _).trans (add_le_add (vacuum_partial_bound d) hf)

theorem vacuum_range (s a : ℝ) : ∃ D > 0, ∀ d ∈ domain s a, vacuumEnergy (weaken d) ≤ D / exp 1 := by
  obtain ⟨M,hM⟩ := (compact s a).exists_bound_of_continuousOn
    (vacuumEnergy_smooth.continuous.continuousOn)
  refine ⟨(|M|+1)*exp 1, by positivity,fun d hd => ?_⟩
  rw [mul_div_cancel_right₀ _ (Real.exp_pos 1).ne']
  exact (le_abs_self _).trans ((hM _ (mem_compactSet hd)).trans
    ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))

theorem RateRemainder.nine (w : Window u a) (hB : 0 ≤ B) (h : RateRemainder u a B)
    (ht : T ≤ a) : ∃ D > 0, ∃ C ≥ 0, BoundNine T D C w vacuumEnergy := by
  obtain ⟨D,hD,hE⟩ := vacuum_range s a
  obtain ⟨J,_,hj⟩ := clip_derivative_cap w.pos
  have hr := finitePrice_nonneg hB c s a
  have hc : 0 ≤ 4 + J^2 * finitePrice c s a B := by positivity
  refine ⟨D,hD,_,hc,fun t ht' x p => ?_⟩
  have hd : world s t w.pos x p ∈ domain s a := TorusAtlas.Clip.domain_bound w.pos
    (show |s+t-s| ≤ a from by simpa only [add_sub_cancel_left] using ht'.trans ht) _ _
  exact (vacuum_transport w hB h hj (ht'.trans ht) x p).trans
    (mul_le_mul_of_nonneg_left (cost_phi (vacuumEnergy_pos _) (hE _ hd)) hc)

#print axioms vacuum_transport
#print axioms RateRemainder.nine
end ADM.Quantum.Osgood

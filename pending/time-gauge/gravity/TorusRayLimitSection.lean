import TorusRayLimitPacket

/-! # Finite Hamiltonians at saturated profiles -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Filter Set
open LatticeCharge (Site)
open TorusQuantum (Mode)
open AntiWick.Infinite (embed AllMode neutral physical)
open AntiWick.Infinite.Ray (packet packet_unit packet_limit uniform_residual scalar_phase)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c a : ℝ} {u : Atlas s c} {r t : ℝ}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)

private theorem finite_eq (S : Finset Site) {v : ℝ} (hv : |v-s| ≤ a) :
    finite b ρ ha S v = sectionOp b ρ ha S hv := by
  unfold finite
  congr 1
  exact time_eq hv

/-- One radial saturation limit yields the finite-section approximate energy
on an explicit sequence of normalized translation-neutral vectors. -/
theorem finite_residual (S : Finset Site) {v : ℝ} (hv : |v-s| ≤ a)
    (d : State) (hd : d ∈ domain s a) (z : Labels) (hz : ∀ i, ‖z i‖ = 1)
    (hs : Tendsto (fun w : ℝ × Labels => weaken (data b ρ ha.pos b.unit v (w.1 • w.2)))
      (atTop ×ˢ 𝓝 z) (𝓝 (weaken d))) :
    Tendsto (fun n => ‖finite b ρ ha S v (packet (z ∘ embed S) n) -
      (u.H (cutoff S d) : ℂ) • packet (z ∘ embed S) n‖) atTop (𝓝 0) := by
  rw [finite_eq b ρ ha S hv]
  refine section_packet S z hz (part b ρ ha S b.unit v)
    (section_measurable b ρ ha hv S b.unit) (section_bound b ρ ha hv S b.unit)
    (section_invariant b ρ ha hv S) ?_ _ ?_
  · intro y y' e
    rw [section_formula,section_formula,e]
  · have hmem := mem_compactSet (cutoff_mem S hd)
    rw [commute] at hmem
    have hlim := (ha.analytic _ hmem).continuousAt.tendsto.comp
      (((cutoff S).continuous.tendsto _).comp hs)
    simpa only [part,Atlas.H,commute,Function.comp_def] using hlim

/-- Only the weakened profile is assumed continuous. -/
theorem section_uniform (S : Finset Site) (hc : ∀ v ∈ Icc r t, |v-s| ≤ a)
    (F : ℝ → State) (hm : ∀ v ∈ Icc r t, F v ∈ domain s a)
    (hf : ContinuousOn (fun v => weaken (F v)) (Icc r t))
    (z : Labels) (hz : ∀ i, ‖z i‖ = 1)
    (hs : ∀ v : ℝ, |v-s| ≤ a → Tendsto
      (fun w : ℝ × Labels => weaken (data b ρ ha.pos b.unit v (w.1 • w.2)))
      (atTop ×ˢ 𝓝 z) (𝓝 (weaken (F v)))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ Icc r t,
      ‖finite b ρ ha S v (packet (z ∘ embed S) n) -
        (u.H (cutoff S (F v)) : ℂ) • packet (z ∘ embed S) n‖ ≤ ε := by
  have hcont : ContinuousOn (fun v => u.H (cutoff S (F v))) (Icc r t) := by
    have hmem : MapsTo (fun v => cutoff S (weaken (F v))) (Icc r t) (compactSet s a) := by
      intro v hv
      change cutoff S (weaken (F v)) ∈ compactSet s a
      rw [← commute]
      exact mem_compactSet (cutoff_mem S (hm v hv))
    have hc' := ha.cont.comp ((cutoff S).continuous.comp_continuousOn hf) hmem
    simpa only [Atlas.H,commute,Function.comp_def] using hc'
  exact uniform_residual (cylinder b ρ ha S) (fun v => u.H (cutoff S (F v))) hcont
    (packet (z ∘ embed S)) (packet_unit _ (fun i => hz (embed S i)))
    (fun v hv => finite_residual b ρ ha S (hc v hv) (F v) (hm v hv) z hz (hs v (hc v hv)))

#print axioms finite_residual
#print axioms section_uniform

end ADM.Quantum.TorusAtlas.Clip.Boundary

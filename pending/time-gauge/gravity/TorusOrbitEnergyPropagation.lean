import TorusOrbitEnergyFixed

/-! # Nonlinear quantum propagation on the de Sitter interval -/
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
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Initialized Localized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

/-- The barrier and its entire propagation statement hold simultaneously
for all normalized families localized at the zero label. -/
theorem vacuum_propagation (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (ht : 0 ≤ T) (ht' : T ≤ a) :
    ∃ F, OrbitMinimum T (costAt β ρ w vacuumEnergy) F ∧
      ∀ ψ : ℝ → ↥neutral, Localized 0 ψ → Propagates T β ρ w F (fun _ => 0) ψ := by
  obtain ⟨_,_,_,_,F,hF,hB,q⟩ := vacuum_barrier β ρ w ht ht'
  exact ⟨F,hF,fun _ hp => hB.propagates q hp⟩

/-- Actual prepared neutral packets from the exact initial Einstein data. -/
theorem vacuum_prepared (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (ht : 0 ≤ T) (ht' : T ≤ a) :
    ∃ ψ : ℝ → ↥neutral, Initialized 0 ψ ∧
      ∃ F, OrbitMinimum T (costAt β ρ w vacuumEnergy) F ∧
        Propagates T β ρ w F (fun _ => 0) ψ := by
  obtain ⟨D,hD,C,hC,h9⟩ := vacuum_nine w ht'
  obtain ⟨F,hF,_,_,ψ,hi,hp⟩ := (vacuum_path w ht ht').prepare
    (vacuum_regular s w.pos) hD hC h9 (center_vacuum u) β ρ
  rw [center_labels] at hi hp
  exact ⟨ψ,hi,F,hF,hp⟩

/-- The full Husimi law converges to a point, uniformly in clock time on
the window. This includes probes which break the residual symmetry. -/
theorem vacuum_husimi (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (ht : 0 ≤ T) (ht' : T ≤ a) (hp : Localized 0 ψ)
    {f : Labels → ℝ} {M : ℝ} (hf : Continuous f) (hb : ∀ z, |f z| ≤ M) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      Packet.husimi (packetState β ρ w ψ h t) h f - f 0) := by
  obtain ⟨_,_,q⟩ := vacuum_propagation β ρ w ht ht'
  simpa only [orbit_center] using (q ψ hp).2.2.2.2 f hf M hb

theorem fixed_husimi (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (ht : 0 ≤ T) (ht' : T ≤ a) {v : ↥neutral} (hv : ‖v‖ = 1)
    {f : Labels → ℝ} {M : ℝ} (hf : Continuous f) (hb : ∀ z, |f z| ≤ M) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      Packet.husimi (clockU (atPlanck β h) ρ w t v) h f - f 0) :=
  vacuum_husimi β ρ w ht ht' (fixed_localized hv) hf hb

#print axioms vacuum_propagation
#print axioms vacuum_prepared
#print axioms vacuum_husimi
#print axioms fixed_husimi
end ADM.Quantum.Osgood

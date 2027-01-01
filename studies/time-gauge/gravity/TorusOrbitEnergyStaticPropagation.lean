import TorusOrbitEnergyStaticLabel

/-! # Finite-time quantum propagation at a nonzero static anisotropic metric -/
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
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Initialized Localized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

theorem static_barrier (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (M : Margin u a e) (S : StaticScaling u a e) (h : StaticBounds u a e L)
    (ht : 0 ≤ T) (ht' : T ≤ a/2) :
    ∃ D > 0, ∃ C ≥ 0, ∃ F, OrbitMinimum T (costAt β ρ M.window (staticEnergy u e)) F ∧
      Barrier T D C β ρ M.window F ∧ Track T F (fun _ => staticLabel β ρ e) := by
  obtain ⟨D,hD,C,hC,h9⟩ := static_nine M S h ht'
  obtain ⟨F,hF,hB,v⟩ := (static_path M h ht (by linarith)).barrier
    (static_regular M h) hD hC h9 β ρ
  exact ⟨D,hD,C,hC,F,hF,hB,v.barrier_track hB⟩

theorem static_propagation (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (M : Margin u a e) (S : StaticScaling u a e) (h : StaticBounds u a e L)
    (ht : 0 ≤ T) (ht' : T ≤ a/2) :
    ∃ F, OrbitMinimum T (costAt β ρ M.window (staticEnergy u e)) F ∧
      ∀ ψ : ℝ → ↥neutral, Localized (staticLabel β ρ e) ψ →
        Propagates T β ρ M.window F (fun _ => staticLabel β ρ e) ψ := by
  obtain ⟨_,_,_,_,F,hF,hB,q⟩ := static_barrier β ρ M S h ht ht'
  exact ⟨F,hF,fun _ hp => hB.propagates q hp⟩

theorem static_prepared (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (M : Margin u a e) (S : StaticScaling u a e) (h : StaticBounds u a e L)
    (ht : 0 ≤ T) (ht' : T ≤ a/2) :
    ∃ ψ : ℝ → ↥neutral, Initialized (staticLabel β ρ e) ψ ∧
      ∃ F, OrbitMinimum T (costAt β ρ M.window (staticEnergy u e)) F ∧
        Propagates T β ρ M.window F (fun _ => staticLabel β ρ e) ψ := by
  obtain ⟨D,hD,C,hC,h9⟩ := static_nine M S h ht'
  obtain ⟨F,hF,_,_,ψ,hi,hp⟩ := (static_path M h ht (by linarith)).prepare
    (static_regular M h) hD hC h9 (static_vacuum M (r:=s) (by simpa using M.pos.le)) β ρ
  exact ⟨ψ,hi,F,hF,hp⟩

def staticPacket (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (e : Hom) :=
  Packet.Fixed.packet (staticLabel β ρ e) (staticLabel_square β ρ e)

theorem staticPacket_localized (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (M : Margin u a e) :
    Localized (staticLabel β ρ e) (staticPacket β ρ e) :=
  Packet.Chart.fixed β ρ u (M.center_inside (r:=s) (by simpa using M.pos.le))
    (static_vacuum M (r:=s) (by simpa using M.pos.le)) (staticLabel_square β ρ e)

theorem static_coherent (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (M : Margin u a e) (S : StaticScaling u a e) (h : StaticBounds u a e L)
    (ht : 0 ≤ T) (ht' : T ≤ a/2) :
    ∃ F, OrbitMinimum T (costAt β ρ M.window (staticEnergy u e)) F ∧
      Propagates T β ρ M.window F (fun _ => staticLabel β ρ e) (staticPacket β ρ e) := by
  obtain ⟨F,hF,hp⟩ := static_propagation β ρ M S h ht ht'
  exact ⟨F,hF,hp _ (staticPacket_localized β ρ M)⟩

theorem static_husimi (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (M : Margin u a e) (S : StaticScaling u a e) (h : StaticBounds u a e L)
    (ht : 0 ≤ T) (ht' : T ≤ a/2) (hp : Localized (staticLabel β ρ e) ψ)
    {f : Labels → ℝ} {B : ℝ} (hf : Continuous f) (hb : ∀ z, |f z| ≤ B) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      Packet.husimi (packetState β ρ M.window ψ h t) h f - f (staticLabel β ρ e)) := by
  obtain ⟨_,_,q⟩ := static_propagation β ρ M S h ht ht'
  simpa only [staticLabel_orbit] using (q ψ hp).2.2.2.2 f hf B hb

#print axioms static_barrier
#print axioms static_propagation
#print axioms static_prepared
#print axioms staticPacket_localized
#print axioms static_coherent
#print axioms static_husimi
end ADM.Quantum.Osgood

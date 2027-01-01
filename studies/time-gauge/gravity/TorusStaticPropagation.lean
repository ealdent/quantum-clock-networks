import TorusStaticEinstein
import TorusOrbitEnergyStaticPropagation

/-! # Physical packets on exact anisotropic Einstein histories -/
noncomputable section
namespace ADM.Quantum.Osgood.Static
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler LatticeLift LatticeReduced
open LatticeChart (Complement Mcost scalarEq vectorEq shifted)
open LatticeAtlas (Free)
open TorusModuli (Hom uniform)
open TorusAtlas (Atlas Ball Coord frame frame_free line)
open TorusAtlas.Clip (Window domain domain_iff)
open EinsteinKinetic (MatJet)
open Real (exp)
variable {s c a r : ℝ} {u : Atlas s c} {e : Hom} {x p : Coord}

open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Packet (Labels Localized)
open TorusAtlas.Clip (window_exists)
variable {T : ℝ} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

theorem small (m : Margin u a e) : ‖e‖ ≤ a := m.small.trans (by linarith [m.pos])

theorem propagation (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (m : Margin u a e) (he : ‖e‖ ≤ 1/768000) (ht : 0 ≤ T) (ht' : T ≤ a/2) :
    ∃ F, OrbitMinimum T (costAt β ρ m.window (staticEnergy u e)) F ∧
      ∀ ψ : ℝ → ↥neutral, Localized (staticLabel β ρ e) ψ →
        Propagates T β ρ m.window F (fun _ => staticLabel β ρ e) ψ := by
  obtain ⟨S,L,h⟩ := geometry m.window (small m) he
  exact static_propagation β ρ m S h ht ht'

theorem tracking (m : Margin u a e) (he : ‖e‖ ≤ 1/768000) (ht : 0 ≤ T) (ht' : T ≤ a/2)
    (hp : Localized (staticLabel β ρ e) ψ) {f : Labels → ℝ} {B : ℝ}
    (hf : Continuous f) (hb : ∀ z, |f z| ≤ B) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      AntiWick.Infinite.Packet.husimi (packetState β ρ m.window ψ h t) h f -
        f (staticLabel β ρ e)) := by
  obtain ⟨S,L,h⟩ := geometry m.window (small m) he
  exact static_husimi β ρ m S h ht ht' hp hf hb

theorem family (u : Atlas s c) :
    ∃ a > 0, ∃ w : Window u a, ∃ δ > (0:ℝ), ∀ e : Hom, ‖e‖ ≤ δ →
      TorusAtlas.Noether.HamiltonOn u (history s e) (Ioo (-a) a) ∧
      ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width),
        Localized (staticLabel β ρ e) (staticPacket β ρ e) ∧
        ∃ F, Propagates (a/2) β ρ w F (fun _ => staticLabel β ρ e) (staticPacket β ρ e) := by
  obtain ⟨b,h⟩ := window_exists u
  let a := b/3
  have ha : 0 < a := div_pos h.pos (by norm_num)
  have hw : Window u (3*a) := by rw [show 3*a = b by dsimp [a]; ring]; exact h
  have w : Window u a := (show Margin u a 0 from ⟨hw,by rw [norm_zero]; positivity⟩).window
  refine ⟨a,ha,w,min (a/4) (1/768000),by positivity,?_⟩
  intro e he
  have m : Margin u a e := ⟨hw,(le_min_iff.mp he).1⟩
  refine ⟨solution w (small m),?_⟩
  intro β ρ
  obtain ⟨F,_,hF⟩ := propagation β ρ m (le_min_iff.mp he).2 (by positivity) le_rfl
  have hp := staticPacket_localized β ρ m
  exact ⟨hp,F,hF _ hp⟩

#print axioms small
#print axioms propagation
#print axioms tracking
#print axioms family

end ADM.Quantum.Osgood.Static

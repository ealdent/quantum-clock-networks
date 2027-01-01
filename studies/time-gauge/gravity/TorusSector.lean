import TorusSectorAgreement

/-! # Identifying the quantum restriction to the vacuum chart by measurements -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open TensorForm (Index)
open Chart (canonical)
variable {s c a : ℝ} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

def Restricted (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (a : ℝ) (ψ : ℝ → ↥neutral) :=
  Supported (carrier b ρ a) ψ ∧ ∀ j, Escaped ψ j 0

variable (F G : Test) {r : ℝ}

theorem vacuum_bound (ha : Window u a) (hr : |r-s| ≤ a) (hC : 0 ≤ C) :
    (∀ z ∈ vacuumSet b ρ u a r, |F.f z| ≤ C) ↔
    ∀ ψ : ℝ → ↥neutral, Restricted b ρ a ψ →
      ∀ t > C, ∀ᶠ h in 𝓝[>] (0:ℝ), ‖F.op h (ψ h)‖ < t := by
  rw [exact_bound F hC]
  simp_rw [vacuum_iff b ρ ha hr,Restricted]

theorem vacuum_agreement (ha : Window u a) (hr : |r-s| ≤ a) :
    EqOn F.f G.f (vacuumSet b ρ u a r) ↔
    ∀ ψ : ℝ → ↥neutral, Restricted b ρ a ψ →
      Tendsto (fun h => ‖F.op h (ψ h) - G.op h (ψ h)‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [agreement]
  simp_rw [vacuum_iff b ρ ha hr,Restricted]

theorem propagate {φ : ℝ → ↥neutral} {a' T : ℝ} {e : ScaleTT.Frame} {σ : TorusQuantum.Width}
    {ha : Window u a} (hp : Supported (carrier b ρ a) ψ) (hq : Supported (carrier e σ a') φ)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), TorusAtlas.Clip.Defect.Moves ha T h (ψ h) (φ h)) :
    Restricted b ρ a ψ ↔ Restricted e σ a' φ := by
  exact ⟨fun hv => ⟨hq,fun j => (hv.2 j).motion hm⟩,
    fun hv => ⟨hp,fun j => (hv.2 j).motion (hm.mono fun _ hl => hl.reverse)⟩⟩

#print axioms vacuum_bound
#print axioms vacuum_agreement
#print axioms propagate

end ADM.Quantum.AntiWick.Infinite.Packet.Sector

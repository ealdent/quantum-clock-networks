import TorusGravitonStrong
import TorusGravitonSequence

/-! # Successive unknown epochs of one evolving neutral state -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open AntiWick.Infinite (End)
open Sample (ev ev_eq ev_real Hilbert)
variable {N : ℕ} {x : Hilbert} {y ε : ℝ}

open AntiWick.Infinite (vacuum_unit)
variable {n l : ℕ} {h C D : ℝ} {ψ : ℝ → Hilbert}

open TorusAtlas.Clip.Boundary (particles)
variable {h₀ : ℝ} {X : ℝ → ℝ → Hilbert}

open Sample (raw resolution resolution_pos)
variable {δ η b : ℝ} {K L : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}

def motion (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h t : ℝ) : Sequence.Motion := clockU (atPlanck β h) ρ w t

theorem tracks (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β) :
    Sequence.Tracks a timeMeter (motion β ρ w) where
  selfadjoint _ _ := reader_sa _
  accurate x hu ε hε := by
    filter_upwards [strong w ρ hu hε] with h hh
    exact hh β hm

theorem repeatable (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β) :
    ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] (0:ℝ)) atTop ∧
      ∀ x : Hilbert, ‖x‖ = 1 → ∀ ε δ : ℝ, 0 < ε → 0 < δ →
        ∀ᶠ h in 𝓝[>] (0:ℝ), Sequence.Repeated a (timeMeter h) (motion β ρ w h)
          x (N h) ε δ :=
  (tracks w ρ hm).repeatable

#print axioms tracks
#print axioms repeatable

end ADM.Quantum.Osgood.Pair

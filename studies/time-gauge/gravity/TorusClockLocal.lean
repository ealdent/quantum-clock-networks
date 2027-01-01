import TorusRead
import TorusClipFlow

/-! # A common clock calibration for every sufficiently large spatial cutoff -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Clock
open Filter Set MeasureTheory
open AntiWick.Infinite (neutral)
open TorusRead (balanced read Ramp window frequency sample)
open scoped InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

variable (ha : Window u a)

def test (ha : Window u a) (p x : ↥neutral) :=
  TorusRead.read (continuum b ρ ha) (rate b c) s p x

def finiteTest (ha : Window u a) (p x : ↥neutral) (S : Finset Site) :=
  TorusRead.read (cylinder b ρ ha S) (rate b c) s p x

/-- One decoder on a fixed scale interval. After a cutoff chosen for the
desired accuracy, it covers every true scale on the interval and all sample sizes. -/
def Calibrated (ha : Window u a) (p x : ↥neutral) (v : ℝ) : Prop :=
  ∃ r > 0, window s r ⊆ Ioo (s-a) (s+a) ∧
    ∃ h : Ramp (test b ρ ha p x) s r v,
      ∀ η > 0, ∀ᶠ S in atTop, Ramp (finiteTest b ρ ha p x S) s r v ∧
        ∀ t ∈ window s r, ∀ N : ℕ, 0 < N →
          (sample (finiteTest b ρ ha p x S t) N).real {bits | η < |t - h.decode (TorusRead.frequency bits)|} ≤
            4 / ((N:ℝ) * (v*η)^2)

theorem calibration {p x : ↥neutral} {v : ℝ} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hd : HasDerivAt (test b ρ ha p x) v s) (hv : v ≠ 0) : Calibrated b ρ ha p x v := by
  have hs : s ∈ Ioo (s-a) (s+a) := ⟨sub_lt_self _ ha.pos,lt_add_of_pos_right _ ha.pos⟩
  refine TorusRead.stable_readout (A:=continuum b ρ ha) hp hx hd hv
    (rate_ne b u.branch) (cylinder b ρ ha) hs ?_
  intro ε hε
  filter_upwards [energy_limit ha ε hε] with S hS t _
  exact hS b ρ t

#print axioms calibration

end ADM.Quantum.TorusAtlas.Clip.Clock

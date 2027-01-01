import TorusCanonicalSurface
import SliceFluxExperiment

/-! # Translate a proper clock and signed expansion into two finite graph pulses -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance conformal)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}


open TorusAtlas.Clip.Boundary (particles)
open ADM.Slice.GraphFlux.ProperNormal
variable {ι : Type} {V : R}

structure Candidate where
  slope : ℝ
  clock : R
  valid : Spacelike (conformal slope clock)

def Candidate.graph (b : Candidate) := conformal b.slope b.clock

def Candidate.usable (b : Candidate) (q : Setting) := q.Works b.slope b.graph

def Candidate.p (b : Candidate) (q : Setting) := q.prob b.slope b.graph

def Candidate.test (b : Candidate) (k : Spacelike V) (q : Setting) (h : b.usable q) :=
  Trial.ofGraph (Setting.Works.space h) k q.port (q.target b.slope b.graph).2

theorem Candidate.read (b : Candidate) (k : Spacelike V) (q : Setting) (h : b.usable q) :
    (b.test k q h).prob (Fock.embed Fock.ground) (1/16) = b.p q :=
  Setting.Works.readout h k Fock.ground_norm

theorem Candidate.finite {b d : Candidate} (hne : b ≠ d) (L : ℕ) :
    ∃ q : Setting, L ≤ q.width ∧ L ≤ q.first ∧ L ≤ q.second ∧
    b.usable q ∧ d.usable q ∧ b.p q ≠ d.p q := by
  have hp : ¬ (b.slope = d.slope ∧ b.clock = d.clock) := by
    rcases b with ⟨b',T,hb⟩
    rcases d with ⟨d',U,hd⟩
    change ¬ (b' = d' ∧ T = U)
    rintro ⟨rfl,rfl⟩
    exact hne rfl
  obtain ⟨q,hw,h₁,h₂,hb,hd,he,-⟩ := finite_experiment b.valid d.valid hp L
  exact ⟨q,hw,h₁,h₂,hb,hd,he⟩

abbrev Choice (B : ι → Candidate) := {z : ι × Setting // (B z.1).usable z.2}

def loadCandidate (B : ι → Candidate) (k : Spacelike V) (z : Choice B) :=
  (B z.val.1).test k z.val.2 z.property
#print axioms Candidate.read
#print axioms Candidate.finite

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface

import TorusCanonicalShearGatePorts
import TorusCanonicalShearGateEinstein

/-! # An actual normalized Einstein metric entry moves an arbitrary graph -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}

open ADM.Slice.Kick (pulse pulse_norm pulse_unitary pulse_eq_kick)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {w : Window u a}
  {K : Set Fock.Space} {δ C : ℝ}

variable {Y : ℝ → ℝ → End} {d : ℝ → ℝ} {J : Reserve E} {R : ℕ}

open Surface (Source Trial)
open Pair.Sample (IsPOVM)
open ADM.Slice.GraphFlux (chance)

variable {M : ℕ → Marks} {Z : ℝ → ℝ → End} {e : ℝ → ℝ}


/-- Fixed test, reference and gains. The only `t`-dependent component is
the full nonlinear evolution appearing in the shear sample. -/
def asks (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (j : Fin 5) (J : Reserve E) (R : ℕ) (M : ℕ → Marks) (b : Surface.Trial)
    (l r : ℝ) (n : ℕ) (L : Marks) (h t : ℝ) :=
  question (delayedTrial J R M (sampleAt w β ρ j) b l r) (reference J R b) n L h t

variable (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
  (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (J : Reserve E) (R : ℕ)

theorem asks_povm (j : Fin 5) (M : ℕ → Marks) (b : Surface.Trial)
    (l r : ℝ) (n : ℕ) (L : Marks) (h t : ℝ) :
    IsPOVM (asks w β ρ j J R M b l r n L h t) := by
  have hy := sampleAt_sa w β ρ j h t
  have hz := IsSelfAdjoint.one End
  exact order_povm ((unitary End).mul_mem
    ((unitary End).mul_mem (advance_unit J R (M n) L hy (-l))
      (send_unit J R n L hz b.detector r)) (advance_unit J R (M n) L hy l))
    (send_unit J R n L hz b.standard b.strength) Complex.norm_I

include q hb in
theorem graph (hm : Tendsto M atTop atTop) (b : Surface.Trial)
    (l r : ℝ) (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K, ∀ (g : TorusAtlas.Gauge u) (y : ADM.Slice.X),
      let d := ADM.Slice.Branch.Tensor.ratio a j
        ((ADM.Slice.Einstein.segmentFrame g (ADM.Slice.Signal.segment q)).g (t,y))
      |ev (pre J R a ρ j p h x) (asks w β ρ j J R M b l r n L h t 1) -
        chance b.admissible x b.index (Regraph.later b.test.T (l*d)) b.test.F r| < δ := by
  filter_upwards [((response q w hb β ρ J R).time hm b l r).yes hK hδ] with n hn
  filter_upwards [hn] with L hL
  filter_upwards [hL] with h hh t ht x hx g y
  dsimp only
  rw [ADM.Slice.Branch.Tensor.ratio_eq q g y ht]
  exact hh t ht x hx

include q hb in
theorem graph_strength (b : Surface.Trial) (l : ℝ)
    (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, |t| ≤ T → ∀ x ∈ K,
      |ev (pre J R a ρ j p h x) (question (ray J R (sampleAt w β ρ j) b.detector l)
        (reference J R b) n L h t 1) -
        chance b.admissible x b.index b.test.T b.test.F (l*pointer u a γ j t)| < δ :=
  ((response q w hb β ρ J R).strength b l).yes hK hδ

#print axioms graph
#print axioms graph_strength
#print axioms asks_povm
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate

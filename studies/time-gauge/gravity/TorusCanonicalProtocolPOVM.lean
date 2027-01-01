import TorusCanonicalProtocolBounds

/-! # The joint finite experiment on the physical gravitational system -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase phase_norm phase_add angle)
open Smear (Profile)
open Scalar (omega)
open HJ.Flow (hubble)
open Measurement (epoch epoch_gap)
open scoped Real
namespace Spectrum
variable {δ r t d : ℝ} {b : Slot} {p : Profile δ} {m : Fock.Mode}

open Pair.Sample (ev IsPOVM)
open Trials (Record empirical risk weight)
open scoped BigOperators Classical
variable {A : Finset Site} {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {N count : ℝ → ℕ} {n : ℕ} {radius : ℝ}

open Fock.Pulse (U U_norm U_zero localUnitary)
open Apparatus (mean)
variable (L : ArrayClock p b s c a) {x : Fock.Space} {B : Device}

variable {P L} (R : Protocol P L K)

abbrev Protocol.Result (h : ℝ) := Cascade.Joint (fun _ : R.Tape h => 2)
def Protocol.outcomes (h : ℝ) := Fintype.card (R.Result h)

def Protocol.unpack (h : ℝ) : Fin (R.outcomes h) ≃ R.Result h :=
  (Fintype.equivFin _).symm

def Protocol.display (h : ℝ) (i : Fin (R.outcomes h)) := L.display (R.unpack h i).1
def Protocol.keep (h : ℝ) (i : Fin (R.outcomes h)) := (R.unpack h i).2 = 0

/-- The decision rule is fixed in advance but can depend on every chip. -/
def Protocol.test (h : ℝ) (G : R.Tape h → Device) (i : Fin (R.outcomes h)) : End :=
  Cascade.jointEffect (R.kraus h) (fun r => testBit P h (G r)) (R.unpack h i)

theorem Protocol.test_valid (h : ℝ) {G : R.Tape h → Device}
    (hs : ∀ r, IsSelfAdjoint (G r)) (hb : ∀ r, ‖G r‖ ≤ 1) :
    IsPOVM (R.test h G) :=
  Cascade.joint_povm (R.complete h) (F:=fun r => testBit P h (G r))
    (fun r => test_povm P h (hs r) (hb r))

theorem Protocol.support (h : ℝ) (G : R.Tape h → Device) (i : Fin (R.outcomes h)) :
    Supported (D.sites (P.level h) ∪ Pair.band (P.band h)) (R.test h G i) :=
  Cascade.joint_supported
    (A:=R.kraus h) (F:=fun r => testBit P h (G r))
    (fun _ => step_support ..) (fun _ => step_star ..)
    (fun r => test_supported P h (G r)) _

theorem Protocol.coarse (h : ℝ) (G : R.Tape h → Device) (p : R.Result h → Prop) :
    (∑ i ∈ Finset.univ.filter (fun i => p (R.unpack h i)), R.test h G i) =
      ∑ r, ∑ j : Fin 2, if p ⟨r,j⟩ then
        Cascade.jointEffect (R.kraus h) (fun r => testBit P h (G r)) ⟨r,j⟩ else 0 := by
  rw [Finset.sum_filter]
  have hs := (R.unpack h).sum_comp (fun q => if p q then
    Cascade.jointEffect (R.kraus h) (fun r => testBit P h (G r)) q else 0)
  rw [Fintype.sum_sigma] at hs
  exact hs

def Protocol.effects (B : Device) (h : ℝ) := R.test h (fun _ => B)
def Protocol.prep (x : Fock.Space) (h : ℝ) := R.input h x

theorem Protocol.valid (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) (h : ℝ) :
    IsPOVM (R.effects B h) :=
  R.test_valid h (G:=fun _ => B) (fun _ => hs) (fun _ => hb)

#print axioms Protocol.test_valid
#print axioms Protocol.support
#print axioms Protocol.coarse
#print axioms Protocol.valid

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical

import TorusCanonicalPrices
import TorusCanonicalQuotient

/-! # One stationary physical detector and a readout of its whole record -/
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

variable (L : ArrayClock p b s c a)
variable {P L} (R : Run P L)

def Run.size (h : ℝ) := Fintype.card (Record Chip (R.steps h))

def Run.start (h : ℝ) := L.launch P h (R.steps h)

def Run.effects (h : ℝ) (j : Fin (R.size h)) :=
  Cascade.effect (L.operators P h (R.cutoff h) (R.steps h))
    ((Cascade.index Chip (R.steps h)).symm j)

def Run.report (h : ℝ) (j : Fin (R.size h)) :=
  L.display ((Cascade.index Chip (R.steps h)).symm j)

theorem Run.size_eq (h : ℝ) : R.size h = 10 ^ R.steps h := by
  simp [Run.size,Record,Chip]

theorem Run.unit (h : ℝ) : ‖R.start h‖ = 1 :=
  L.scan.ready_unit P _ _

theorem Run.normalized (h : ℝ) : IsPOVM (R.effects h) :=
  Cascade.povm (L.full P h (R.cutoff h) (R.steps h)) _

theorem Run.finite (h : ℝ) (j : Fin (R.size h)) :
    Supported (D.sites (P.level h) ∪ Pair.band (P.band h)) (R.effects h j) :=
  Cascade.effect_supported
    (step_support P p b L.site _ _ _) (step_star P p b L.site _ _ _)
    ((Cascade.index Chip (R.steps h)).symm j)

theorem Run.event (h : ℝ) (t : Reading a) (ε : ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j => ε ≤ |t.val - R.report h j|), R.effects h j) =
      Cascade.event (L.operators P h (R.cutoff h) (R.steps h))
        (fun x : Record Chip (R.steps h) => L.bad ε t x) := by
  rw [Cascade.event,Finset.sum_filter,Finset.sum_filter]
  exact (Cascade.index Chip (R.steps h)).symm.sum_comp
    (fun x => if L.bad ε t x then Cascade.effect (L.operators P h (R.cutoff h) (R.steps h)) x else 0)

theorem Run.calibrated {β : ScaleTT.Frame} (hb : Pair.Matched s β) :
    Quotient.Calibrated β ρ w R.start R.effects R.report := by
  intro ε he q hq
  filter_upwards [R.fine he hq] with h hh t
  rw [R.event]
  exact hh β hb t

theorem Run.relational {β : ScaleTT.Frame} (hb : Pair.Matched s β) :
    Quotient.Relational β ρ w R.start R.effects R.report :=
  Quotient.relational β ρ w (fun h _ => R.normalized h) (fun h _ => R.unit h) (R.calibrated hb)

#print axioms Run.size_eq
#print axioms Run.unit
#print axioms Run.normalized
#print axioms Run.finite
#print axioms Run.event
#print axioms Run.calibrated
#print axioms Run.relational

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical

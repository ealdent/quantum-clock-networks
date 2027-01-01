import TorusOrbitBoundRotation

/-! # One unshifted point estimate suffices for the whole grid -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}

def Trial.translated (P : Trial T R) (θ : I → ℝ) : Trial T R :=
  ((P.turnBy 0 (θ 0)).turnBy 1 (θ 1)).turnBy 2 (θ 2)

theorem Trial.translated_sample (P : Trial T R) (θ : I → ℝ) (t : ℝ) (z : Labels) :
    (P.translated θ).sample t z = P.sample t (shiftLabel θ z) := rfl

theorem Trial.translated_total (P : Trial T R) (θ : I → ℝ)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ht : |t| ≤ T) (z : Labels) :
    (P.translated θ).total β ρ w ht z = P.total β ρ w ht (shiftLabel θ z) := by
  rw [translated,turnBy_total,turnBy_total,turnBy_total]
  rfl

def translateFamily (E : ℝ → Labels → ℝ) (θ : I → ℝ) (t : ℝ) (z : Labels) :=
  E t (shiftLabel θ z)

def PointTests (T D C : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (E : ℝ → Labels → ℝ) :=
  ∀ δ > 0, ∃ (R : Finset Site) (P : Trial T R), Approximates D C δ β ρ w E P

theorem Barrier.of_point (hd : 0 < D) (hc : 0 ≤ C)
    (hn : ∀ t, |t| ≤ T → ∀ z, 0 ≤ (F t).value z)
    (hg : Grid T (translateFamily E) F)
    (hp : PointTests T D C β ρ w E) :
    Barrier T D C β ρ w F := by
  refine Barrier.of_grid hd hc hn hg fun δ hδ => ?_
  obtain ⟨R,P,hP,hQ⟩ := hp δ hδ
  refine ⟨R,P.translated,fun θ => ⟨fun t ht z => hP t ht (shiftLabel θ z),?_⟩⟩
  intro t ht z
  rw [Trial.translated_total,Trial.translated_sample]
  apply hQ

#print axioms Barrier.of_point
end ADM.Quantum.Osgood

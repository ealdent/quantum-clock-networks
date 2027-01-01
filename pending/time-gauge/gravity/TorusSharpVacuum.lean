import TorusSharpCompatible
import TorusSharpTest

/-! # The exact vacuum preparation threshold survives sharp shear calibration -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

open AntiWick.Infinite
open Packet.Cost (Within labelAt freeAt size)

def Calibrated (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (T : ℝ) (γ : ℝ → Input) (B : ℝ) :=
  ∃ ψ : ℝ → ↥neutral, Localized (label β ρ γ 0) ψ ∧ Within ψ B ∧
    SharpTracks T γ ρ (packetState β ρ w ψ)

theorem possible_iff (q : Segment u a T ε γ) (hc : Corresponds w T ε γ) (B : ℝ) :
    Calibrated w β ρ T γ B ↔ ∃ ψ : ℝ → ↥neutral, Localized (label β ρ γ 0) ψ ∧ Within ψ B := by
  rw [← joint_budget]
  exact exists_congr fun _ => and_congr_right fun hp => and_congr_right fun _ => mean_iff q hc hp

theorem calibrated_threshold (q : Segment u a T ε γ) (hc : Corresponds w T ε γ)
    (ρ : TorusQuantum.Width) (unit : ℝ) (hu : 0 < unit) (B : ℝ) (ht : |t| ≤ T) :
    Calibrated w (ScaleTT.Frame.instant s unit hu) ρ T γ B ↔
      freeAt (γ 0) + size (u.charge (γ t)) ≤ B := by
  have he := Packet.Cost.instant_threshold u ρ unit hu (q.solution 0 (q.in_time q.zero)).1 B
  rw [labelAt,q.start,← q.solution.conserved isOpen_Ioo isPreconnected_Ioo
    (q.in_time ht) (q.in_time q.zero)] at he
  exact (possible_iff q hc B).trans he

theorem calibrated_vacuum (q : Segment u a T ε γ) (hc : Corresponds w T ε γ)
    (ρ : TorusQuantum.Width) (unit : ℝ) (hu : 0 < unit) (ht : |t| ≤ T) :
    Calibrated w (ScaleTT.Frame.instant s unit hu) ρ T γ (freeAt (γ 0)) ↔
      LatticeExact.Vacuum c (u.z (γ t)) (u.W (γ t)) := by
  have h0 := q.in_time q.zero
  have he := Packet.Cost.instant_vacuum_iff u ρ unit hu (q.solution 0 h0).1
  rw [labelAt,q.start] at he
  rw [possible_iff q hc,label,← he,u.vacuum_iff (q.solution t (q.in_time ht)).1,
    u.vacuum_iff (q.solution 0 h0).1,q.solution.conserved isOpen_Ioo isPreconnected_Ioo
      (q.in_time ht) h0]
#print axioms possible_iff
#print axioms calibrated_threshold
#print axioms calibrated_vacuum

end ADM.Quantum.Sharp.Free

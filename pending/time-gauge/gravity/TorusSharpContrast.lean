import TorusSharpVacuum

/-! # A calibrated and an unresolved family at exactly the vacuum cost -/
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

open AntiWick.Infinite.Packet.Cost (Within freeAt)
universe e

/-- On a vacuum path the free cost is attained both with and without sharp
tracking, even at an arbitrarily prescribed finite measurement precision. -/
theorem vacuum_contrast (q : Segment u a T ε γ) (hc : Corresponds w T ε γ)
    (ρ : TorusQuantum.Width) (unit : ℝ) (hu : 0 < unit)
    (hv : LatticeExact.Vacuum c (u.z (γ 0)) (u.W (γ 0)))
    (m : ℝ → ℕ) (δ R : ℝ → ℝ) (hd : ∀ h > 0, 0 < δ h) :
    let b := ScaleTT.Frame.instant s unit hu
    ∃ ψ φ : ℝ → ↥neutral, Localized (label b ρ γ 0) ψ ∧ Localized (label b ρ γ 0) φ ∧
      Within ψ (freeAt (γ 0)) ∧ Within φ (freeAt (γ 0)) ∧
      SharpTracks T γ ρ (packetState b ρ w ψ) ∧
      Unresolved T ρ R (packetState b ρ w φ) ∧
      (∀ h > 0, Test.Hidden.{e} (m h) (δ h) (packetState b ρ w φ h) (packetState b ρ w ψ h)) ∧
      ∃ F, Propagates T b ρ w F (label b ρ γ) ψ ∧ Propagates T b ρ w F (label b ρ γ) φ := by
  let b := ScaleTT.Frame.instant s unit hu
  obtain ⟨ψ,hp,hb,hs⟩ := (calibrated_vacuum q hc ρ unit hu q.zero).mpr hv
  obtain ⟨z,hz,he,hr⟩ := escape_test_at.{e} b ρ w hp T R m δ hd
  obtain ⟨F,_,hF⟩ := hc b ρ
  exact ⟨ψ,_,hp,hz,hb,within_of_waveLe (fun h hh => (he h hh).1) hb,hs,hr,
    fun h hh => (he h hh).2,F,hF _ hp,hF _ hz⟩
#print axioms vacuum_contrast

end ADM.Quantum.Sharp.Free

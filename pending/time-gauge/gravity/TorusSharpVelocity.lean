import TorusSharpVelocityClassical
import TorusSharpVelocityUniform

/-! # Strong force correspondence on the very same evolved neutral packets -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff
open TorusAtlas (Atlas Coord weaken shearUnit)
open TorusAtlas.Clip (Window Labels)
open Osgood (Detector TimeContinuous UniformZero Propagates clockK unitFrame packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open AntiWick.Infinite (neutral)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000

variable {a c s T ε t : ℝ} {u : Atlas s c} {γ : ℝ → Input}

variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {F : ℝ → Detector} {ψ : ℝ → ↥neutral}

theorem velocityQ_limit (i : Fin 5) (q : Segment u a T ε γ)
    (hp : Propagates T β ρ w F (label β ρ γ) ψ) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      ‖((velocityQ β ρ w i t).dilate (Real.sqrt h)).act (packetState β ρ w ψ h t) -
        Complex.ofReal (deriv (fun r => (γ r).2.1.1 i) t) • packetState β ρ w ψ h t‖) := by
  have hr := moving_reading hp _ (velocityQ_time β ρ w i) (velocityQ_cont β ρ w i)
  intro δ hδ
  filter_upwards [hr δ hδ] with h hh t ht
  rw [(velocityQ_deriv β ρ w i q ht).deriv]
  exact hh t ht

theorem velocityP_limit (i : Fin 5) (q : Segment u a T ε γ)
    (hp : Propagates T β ρ w F (label β ρ γ) ψ) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      ‖((velocityP β ρ w i t).dilate (Real.sqrt h)).act (packetState β ρ w ψ h t) -
        Complex.ofReal (deriv (fun r => (γ r).2.2.1 i) t) • packetState β ρ w ψ h t‖) := by
  have hr := moving_reading hp _ (velocityP_time β ρ w i) (velocityP_cont β ρ w i)
  intro δ hδ
  filter_upwards [hr δ hδ] with h hh t ht
  rw [(velocityP_deriv β ρ w i q ht).deriv]
  exact hh t ht

/-- One packet family and one ℏ threshold work for all ten components at once. -/
theorem velocities (q : Segment u a T ε γ)
    (hp : Propagates T β ρ w F (label β ρ γ) ψ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T → ∀ i : Fin 5,
      let x := packetState β ρ w ψ h t
      ‖((velocityQ β ρ w i t).dilate (Real.sqrt h)).act x -
        Complex.ofReal (deriv (fun r => (γ r).2.1.1 i) t) • x‖ < δ ∧
      ‖((velocityP β ρ w i t).dilate (Real.sqrt h)).act x -
        Complex.ofReal (deriv (fun r => (γ r).2.2.1 i) t) • x‖ < δ := by
  have hq := eventually_all.mpr fun i : Fin 5 => velocityQ_limit i q hp δ hδ
  have hm := eventually_all.mpr fun i : Fin 5 => velocityP_limit i q hp δ hδ
  filter_upwards [hq,hm] with h hq' hm' t ht i
  exact ⟨lt_of_abs_lt (hq' i t ht),lt_of_abs_lt (hm' i t ht)⟩

#print axioms velocities
#print axioms velocityQ_limit
#print axioms velocityP_limit

end ADM.Quantum.Sharp.Free

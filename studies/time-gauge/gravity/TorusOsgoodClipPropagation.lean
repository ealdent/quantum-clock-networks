import TorusOsgoodClipLimit

/-! # Heisenberg correspondence in the actual scale-clock coordinates -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1200000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window time time_mem continuum rate)
variable {s : ℝ} {u : Atlas s c}

variable {ι θ : Type} {L : Filter ι} {l : Filter θ} [NeBot l]
  {F G U : ι → ℝ → Detector} {frame : ι → ScaleTT.Frame} {ρ : TorusQuantum.Width}
  {aₙ bₙ cₙ : θ → ℝ} {v : ι → ↥neutral} {α : ι → ℝ → ℝ} {M : ℝ}

/-- The family of input states can have arbitrary spectator populations. -/
theorem clock_readout (w : Window u a) (hD : 0 < D) (hc : 0 ≤ C)
    (ha : Tendsto aₙ l (𝓝 0)) (hb : Tendsto bₙ l (𝓝 0))
    (hh : Tendsto (fun j => (frame j).hbar) L (𝓝 0))
    (he : ∀ n, ∀ᶠ j in L, ∃ B R P, ClockTest T (aₙ n) (bₙ n) (cₙ n)
      (frame j) ρ w (F j) (G j) B R P)
    (hs : ∀ᶠ j in L, ∀ t, |t| ≤ T → (∀ z, 0 ≤ (F j t).value z) ∧
      ∀ z, |(G j t).value z| ≤ C * phi D ((F j t).value z))
    (hn : ∀ᶠ j in L, ‖v j‖ ≤ 1)
    (hi : Tendsto (fun j => expect (F j 0).act (v j)) L (𝓝 0))
    (hr : ∀ᶠ j in L, ∀ t, |t| ≤ T → ∀ z, |(U j t).value z - α j t| ≤ M)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in L, ∀ t, |t| ≤ T →
      ∀ z, (F j t).value z < δ → |(U j t).value z - α j t| ≤ ε) :
    UniformZero L T (fun j t =>
      ‖(clockU (frame j) ρ w t).symm ((U j t).act (clockU (frame j) ρ w t (v j))) -
        (α j t:ℂ) • v j‖) := by
  have p : Correspondence T D C L l (fun j => clockK (frame j) ρ w) F G
      (fun j => (frame j).hbar) aₙ bₙ cₙ := by
    refine ⟨hD,hc,fun j => clock_regular (frame j) ρ w,
      Eventually.of_forall fun j => (frame j).hbar_pos,hh,ha,hb,?_,hs⟩
    intro n
    filter_upwards [he n] with j hj
    obtain ⟨B,R,P,hp⟩ := hj
    exact ⟨B,R,P,hp.symbolic⟩
  have d := p.readout hn hi hr hl
  intro ε hε
  filter_upwards [d ε hε] with j hj t ht
  specialize hj t ht
  unfold evolved at hj
  rw [clock_flow (frame j) ρ w (p.continuous j) t] at hj
  exact hj

#print axioms clock_readout
end ADM.Quantum.Osgood

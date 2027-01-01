import TorusOsgoodClock

/-! # Removing the spectral cutoff for the selected reduced Hamiltonian -/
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

variable {frame : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {K F G B R P : ℝ → Detector} {η δ γ : ℝ}

/-- The outer Hamiltonians are recomputed Einstein sections with all shears. -/
def ClockSections (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t γ : ℝ) (B P : Detector) : Prop :=
  ∃ (S : ℕ → Finset Site) (Pₙ : ℕ → Detector), Tendsto S atTop atTop ∧ BoundedLimit Pₙ P ∧
    ∀ᶠ n in atTop, Section frame.hbar γ (clockPart frame ρ w (S n) t) B (Pₙ n)

theorem ClockSections.sections {t : ℝ} (e : ClockSections frame ρ w t γ B₀ P₀) :
    Sections frame.hbar γ (clockK frame ρ w t) B₀ P₀ := by
  obtain ⟨S,Pₙ,hs,hp,he⟩ := e
  exact ⟨_,_,clock_limit frame ρ w t hs,hp,he⟩

structure ClockTest (T η δ γ : ℝ) (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (F G B R P : ℝ → Detector) : Prop where
  target : TimeContinuous G
  test : TimeContinuous B
  rate : TimeContinuous R
  slo : ∀ t, |t| ≤ T → ∃ M : ℝ, ∀ᶠ s in 𝓝[≠] t,
    ∀ᵐ z ∂law AllMode, |(s-t)⁻¹ * ((B s).value z - (B t).value z)| ≤ M
  deriv : ∀ t, |t| ≤ T → ∀ᵐ z ∂law AllMode, HasDerivAt (fun s => (B s).value z) ((R t).value z) t
  cylinders : ∀ t, |t| ≤ T → ClockSections frame ρ w t γ (B t) (P t)
  value_error : ∀ t, |t| ≤ T → ∀ z, |(F t).value z - (B t).value z| ≤ η
  rate_error : ∀ t, |t| ≤ T → ∀ z, |(R t).value z + (P t).value z - (G t).value z| ≤ δ

theorem ClockTest.symbolic (e : ClockTest T η δ γ frame ρ w F G B R P) :
    Symbolic T frame.hbar η δ γ (clockK frame ρ w) F G B R P :=
  ⟨e.target,e.test,e.rate,e.slo,e.deriv,fun t ht => (e.cylinders t ht).sections,
    e.value_error,e.rate_error⟩

def clockU (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (t : ℝ) :=
  (continuum frame ρ w).evolve (rate frame c) s (s+t)

theorem ClockTest.balance (e : ClockTest T η δ γ frame ρ w F G B R P)
    {x : ↥neutral} (hx : ‖x‖ ≤ 1) :
    Balance T (2*η + (δ+γ*frame.hbar)*T)
      (observable (fun t => clockU frame ρ w t x) (measureOp F))
      (observable (fun t => clockU frame ρ w t x) (measureOp G)) := by
  have h := e.symbolic.balance frame.hbar_pos (clock_regular frame ρ w) hx
  have he : evolved (clock_regular frame ρ w).path frame.hbar x = fun t => clockU frame ρ w t x :=
    funext fun t => congrArg (fun E : ↥neutral ≃ₗᵢ[ℂ] ↥neutral => E x)
      (clock_flow frame ρ w (clock_regular frame ρ w) t)
  rw [he] at h
  exact h

#print axioms ClockSections.sections
#print axioms ClockTest.balance
end ADM.Quantum.Osgood

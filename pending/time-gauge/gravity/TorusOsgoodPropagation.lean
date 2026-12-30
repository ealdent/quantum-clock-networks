import TorusOsgoodFlow

/-! # Semiclassical propagation via the product Gaussian and true unitary dynamics -/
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
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 720000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusUnitary (Path)
variable {ι θ : Type} {L : Filter ι} {l : Filter θ} [NeBot l]
  {K F G U : ι → ℝ → Detector} {hbar : ι → ℝ}
  {aₙ bₙ cₙ : θ → ℝ} {v : ι → ↥neutral} {α : ι → ℝ → ℝ} {M : ℝ}


/-- The cylinder index n is selected before taking the semiclassical limit.
There is no growth bound on cₙ. All the estimates are on classical symbols. -/
structure Correspondence (T D C : ℝ) (L : Filter ι) (l : Filter θ)
    (K F G : ι → ℝ → Detector) (hbar : ι → ℝ) (aₙ bₙ cₙ : θ → ℝ) : Prop where
  scale : 0 < D
  constant : 0 ≤ C
  continuous : ∀ j, TimeContinuous (K j)
  positive : ∀ᶠ j in L, 0 < hbar j
  limit : Tendsto hbar L (𝓝 0)
  tests : Tendsto aₙ l (𝓝 0)
  transports : Tendsto bₙ l (𝓝 0)
  sections : ∀ n, ∀ᶠ j in L, ∃ B R P, Symbolic T (hbar j) (aₙ n) (bₙ n) (cₙ n)
    (K j) (F j) (G j) B R P
  estimate : ∀ᶠ j in L, ∀ t, |t| ≤ T →
    (∀ z, 0 ≤ (F j t).value z) ∧
    ∀ z, |(G j t).value z| ≤ C * phi D ((F j t).value z)

variable (p : Correspondence T D C L l K F G hbar aₙ bₙ cₙ)

theorem Correspondence.energy (hn : ∀ᶠ j in L, ‖v j‖ ≤ 1)
    (hi : Tendsto (fun j => expect (F j 0).act (v j)) L (𝓝 0)) :
    UniformZero L T (fun j =>
      observable (evolved (p.continuous j).path (hbar j) (v j)) (measureOp (F j))) := by
  refine physical_propagate (K:=fun j => measureOp (K j)) (G:=G) (c:=cₙ)
    p.scale p.constant p.tests p.transports p.limit ?_ ?_ p.estimate ?_
  · filter_upwards [p.positive,hn] with j hj hv
    exact evolved_solves (p.continuous j).path hj hv
  · intro n
    filter_upwards [p.positive,p.sections n] with j hj hs
    obtain ⟨B,R,P,e⟩ := hs
    exact ⟨measureOp B,measureOp R,e.estimate hj (p.continuous j) (evolved_continuous _ _ _)⟩
  · simpa only [evolved_start] using hi

/-- Uniform, two-sided Heisenberg correspondence in Hilbert norm, evaluated on
an arbitrary family with small initial energy expectation. -/
theorem Correspondence.readout (hn : ∀ᶠ j in L, ‖v j‖ ≤ 1)
    (hi : Tendsto (fun j => expect (F j 0).act (v j)) L (𝓝 0))
    (hb : ∀ᶠ j in L, ∀ t, |t| ≤ T → ∀ z, |(U j t).value z - α j t| ≤ M)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in L, ∀ t, |t| ≤ T →
      ∀ z, (F j t).value z < δ → |(U j t).value z - α j t| ≤ ε) :
    UniformZero L T (fun j t =>
      ‖((p.continuous j).path.evolve (hbar j)⁻¹ 0 t).symm
         ((U j t).act (evolved (p.continuous j).path (hbar j) (v j) t)) -
        (α j t:ℂ) • v j‖) := by
  have e := p.energy hn hi
  have r := physical_readout (K:=fun j => measureOp (K j)) (hbar:=hbar) (M:=M)
    (U:=U) (α:=α)
    (by filter_upwards [p.positive,hn] with j hj hv
        exact evolved_solves (p.continuous j).path hj hv)
    e (by filter_upwards [p.estimate,hb] with j hj hv
          exact fun t ht => ⟨(hj t ht).1, hv t ht⟩) hc
  have d := physical_pullback (fun j t => (p.continuous j).path.evolve (hbar j)⁻¹ 0 t)
    (by filter_upwards with j
        intro t _
        rw [evolved_start]
        rfl) r
  simpa only [evolved_start] using d

#print axioms Correspondence.energy
#print axioms Correspondence.readout
end ADM.Quantum.Osgood

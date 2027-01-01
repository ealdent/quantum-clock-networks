import TorusOsgoodClassical
import TorusOsgoodClipPropagation

/-! # Uniform-in-clock Heisenberg correspondence after the full spatial limit -/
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

open TorusAtlas (weaken cutoff includeFinite)
open TorusAtlas.Clip (data restrict projection compactSet)
open TorusQuantum (modeIn decode)
variable {frame β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {R S : Finset Site}

variable {ι : Type} {L : Filter ι}
  {F G U : ℝ → Detector} {b₀ : ι → ScaleTT.Frame}
  {v : ι → ↥neutral} {α : ℝ → ℝ} {M : ℝ}

/-- These hypotheses concern only h-independent classical functions on
the raw product of mode labels, expressed in fixed physical widths. -/
structure Comparison (T D C : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (F G : ℝ → Detector) : Prop where
  scale : 0 < D
  constant : 0 ≤ C
  classical : ∀ t, |t| ≤ T → (∀ z, 0 ≤ (F t).value z) ∧
    ∀ z, |(G t).value z| ≤ C * phi D ((F t).value z)
  cylinders : ∀ ε : ℝ, 0 < ε → ∃ B V R M, ClassicalTest T ε ε β ρ w F G B V R M

structure Reading (T : ℝ) (F U : ℝ → Detector) (α : ℝ → ℝ) : Prop where
  bounded : ∃ M : ℝ, ∀ t, |t| ≤ T → ∀ z, |(U t).value z - α t| ≤ M
  localize : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| ≤ T →
    ∀ z, (F t).value z < δ → |(U t).value z - α t| ≤ ε

/-- The generator is the full reduced Einstein Hamiltonian with the specified
fixed clip. The only semiclassical assumption on the normalized input family
is vanishing initial expectation of the comparison function. -/
theorem Comparison.readout (p : Comparison T D C β ρ w F G) (r : Reading T F U α)
    (hb : ∀ j, (b₀ j).width = β.width)
    (hh : Tendsto (fun j => (b₀ j).hbar) L (𝓝 0))
    (hn : ∀ᶠ j in L, ‖v j‖ ≤ 1)
    (hi : Tendsto (fun j => expect ((F 0).dilate (b₀ j).unit).act (v j)) L (𝓝 0)) :
    UniformZero L T (fun j t =>
      ‖(clockU (b₀ j) ρ w t).symm
         (((U t).dilate (b₀ j).unit).act (clockU (b₀ j) ρ w t (v j))) - (α t:ℂ) • v j‖) := by
  let e (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have q (n : ℕ) : ∃ γ : ℝ, ∀ j, ∃ B V P, ClockTest T (e n) (e n) γ (b₀ j) ρ w
      (measureAt (b₀ j).unit F) (measureAt (b₀ j).unit G) B V P := by
    obtain ⟨B,V,R,M,ht⟩ := p.cylinders (e n) (by unfold e; positivity)
    obtain ⟨γ,hγ⟩ := ht.realize
    refine ⟨γ,fun j => ?_⟩
    obtain ⟨P,hP⟩ := hγ _ (hb j)
    exact ⟨_,_,P,hP⟩
  choose γ hγ using q
  obtain ⟨M,hM⟩ := r.bounded
  refine clock_readout (F:=fun j => measureAt (b₀ j).unit F)
    (G:=fun j => measureAt (b₀ j).unit G)
    (U:=fun j => measureAt (b₀ j).unit U) (α:=fun _ => α)
    (cₙ:=γ) (M:=M) w p.scale p.constant he he hh
    (fun n => Eventually.of_forall (hγ n)) ?_ hn hi ?_ ?_
  · exact Eventually.of_forall fun j t ht =>
      ⟨fun z => (p.classical t ht).1 ((b₀ j).unit • z),
       fun z => (p.classical t ht).2 ((b₀ j).unit • z)⟩
  · exact Eventually.of_forall fun j t ht z => hM t ht ((b₀ j).unit • z)
  · intro ε hε
    obtain ⟨δ,hδ,h⟩ := r.localize ε hε
    exact ⟨δ,hδ,Eventually.of_forall fun j t ht z => h t ht ((b₀ j).unit • z)⟩

#print axioms Comparison.readout
end ADM.Quantum.Osgood

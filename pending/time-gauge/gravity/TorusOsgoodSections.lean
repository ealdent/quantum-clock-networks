import TorusOsgoodLift
import TorusAntiWickStrong

/-! # Outer-section limit at fixed positive ℏ and fixed interior observable -/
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


/-- The measured cylinder can be strictly smaller than the Hamiltonian section.
Only the two low Hessian bounds must be uniform in the outer dimension. -/
def Section (h c : ℝ) (A B P : Detector) : Prop :=
  ∃ (S : Finset Site) (F G : Symbol2 (Mode S)) (s : Finset (Mode S)) (b d : ℝ),
    0 ≤ b ∧ 0 ≤ d ∧ b*d ≤ c ∧ Cyl s G ∧
    (∀ z, secondCost s F z ≤ h^2*b^2) ∧ (∀ z, secondCost s G z ≤ h^2*d^2) ∧
    A.Lifts (embed S) F.toProbe ∧ B.Lifts (embed S) G.toProbe ∧
    P.Lifts (embed S) (poisson h F G)

theorem Section.error (hh : 0 < h) (p : Section h c A₀ B₀ P₀) :
    ‖bracket h A₀.act B₀.act - P₀.act‖ ≤ c*h := by
  obtain ⟨S,F,G,s,b,d,hb,hd,hc,hG,hf,hg,ha,hm,hp⟩ := p
  exact (physical_fixed_test hh hb hd hG hf hg ha hm hp).trans
    (mul_le_mul_of_nonneg_right hc hh.le)

/-- Uniform boundedness of the error and pointwise convergence are required
only almost everywhere for the reference product of standard Gaussian laws. -/
structure BoundedLimit (F : ℕ → Detector) (A : Detector) : Prop where
  bound : ∃ M : ℝ, ∀ᶠ n in atTop, ∀ᵐ z ∂law AllMode, |(F n).value z - A.value z| ≤ M
  limit : ∀ᵐ z ∂law AllMode, Tendsto (fun n => (F n).value z) atTop (𝓝 (A.value z))

theorem BoundedLimit.strong {F : ℕ → Detector} (p : BoundedLimit F A₀) (x : ↥neutral) :
    Tendsto (fun n => (F n).act x) atTop (𝓝 (A₀.act x)) := by
  obtain ⟨M,hM⟩ := p.bound
  exact AntiWick.Infinite.physical_strong (fun n => (F n).value) (fun n => (F n).measurable)
    (fun n => (F n).bounded) (fun n => (F n).invariant) A₀.value A₀.measurable A₀.bounded
    A₀.invariant hM p.limit x

/-- Hamiltonian and Poisson symbol are evaluated at growing outer sections.
The tested cylinder B is fixed throughout this limit. -/
def Sections (h c : ℝ) (A B P : Detector) : Prop :=
  ∃ F G : ℕ → Detector, BoundedLimit F A ∧ BoundedLimit G P ∧
    ∀ᶠ n in atTop, Section h c (F n) B (G n)

theorem Sections.error (hh : 0 < h) (p : Sections h c A₀ B₀ P₀) :
    ‖bracket h A₀.act B₀.act - P₀.act‖ ≤ c*h := by
  obtain ⟨F,G,hf,hg,hp⟩ := p
  obtain ⟨n,hn⟩ := hp.exists
  exact outer_limit (F₀:=fun n => (F n).act) (P₀:=fun n => (G n).act)
    hf.strong hg.strong ((norm_nonneg _).trans (hn.error hh))
    (hp.mono fun _ hi => hi.error hh)

#print axioms Section.error
#print axioms Sections.error
end ADM.Quantum.Osgood

import TorusOrbitBoundDerivative

/-! # A comparison without a limiting signed source or invariant auxiliary tests -/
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


/-- A real test on one finite block of circular variables. Spatial derivatives
have uniform bounds on the interval. Time differentiation is pointwise, with
a locally bounded slope. The cap controls the test also off the interval. -/
structure Trial (T : ℝ) (R : Finset Site) where
  val : ℝ → Probe (Mode R)
  rate : ℝ → Probe (Mode R)
  cap : ℝ
  size : ∀ r z, |(val r).value z| ≤ cap
  cost : ℝ
  jet : ∀ r, |r| ≤ T → JetCap univ (val r).value cost 1
  slo : ∀ r, |r| ≤ T → ∃ M : ℝ, ∀ᶠ l in 𝓝[≠] r, ∀ z,
      |(l-r)⁻¹ * ((val l).value z - (val r).value z)| ≤ M
  derivative : ∀ r, |r| ≤ T → ∀ z, HasDerivAt (fun l => (val l).value z)
    ((rate r).value z) r

def Trial.sample (B : Trial T R) (r : ℝ) (z : Labels) := (B.val r).value (z ∘ embed R)

def Trial.total (B : Trial T R) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) {t : ℝ} (_ht : |t| ≤ T) (z : Labels) :=
  (B.rate t).value (z ∘ embed R) + cylinderRate β ρ w t z (B.val t).value

/-- The same accuracy may be used in both estimates. The test itself can
be signed and can vary along a gauge orbit. -/
structure Dominates (D C ε : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (F : ℝ → Detector) (B : Trial T R) : Prop where
  close : ∀ t, |t| ≤ T → ∀ z, |(F t).value z - B.sample t z| ≤ ε
  drift : ∀ t (ht : |t| ≤ T) z, TangentBound D C ε ε ((F t).value z) (B.total β ρ w ht z)

/-- Only the target and the measurements need to be invariant. -/
structure Barrier (T D C : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (F : ℝ → Detector) : Prop where
  scale : 0 < D
  constant : 0 ≤ C
  nonneg : ∀ t, |t| ≤ T → ∀ z, 0 ≤ (F t).value z
  trials : ∀ ε > 0, ∃ (R : Finset Site) (B : Trial T R), Dominates D C ε β ρ w F B

theorem Dominates.of_approx {B : Trial T R} (hd : 0 < D) (hc : 0 ≤ C)
    (he : ∀ t, |t| ≤ T → ∀ z, |(F t).value z - B.sample t z| ≤ ε)
    (hn : ∀ t, |t| ≤ T → ∀ z, 0 ≤ B.sample t z)
    (hb : ∀ t (ht : |t| ≤ T) z,
      |B.total β ρ w ht z| ≤ C*phi D (B.sample t z) + ε) :
    Dominates D C ε β ρ w F B := by
  refine ⟨he,fun t ht z => TangentBound.of_phi hd hc (hn t ht z) ?_ (hb t ht z)⟩
  linarith only [(abs_le.mp (he t ht z)).1]

theorem Dominates.of_target {B : Trial T R} (hd : 0 < D) (hc : 0 ≤ C) (hε : 0 ≤ ε)
    (he : ∀ t, |t| ≤ T → ∀ z, |(F t).value z - B.sample t z| ≤ ε)
    (hn : ∀ t, |t| ≤ T → ∀ z, 0 ≤ (F t).value z)
    (hb : ∀ t (ht : |t| ≤ T) z,
      |B.total β ρ w ht z| ≤ C*phi D ((F t).value z) + ε) :
    Dominates D C ε β ρ w F B :=
  ⟨he,fun t ht z => TangentBound.of_phi hd hc (hn t ht z)
    (le_add_of_nonneg_right hε) (hb t ht z)⟩

#print axioms Dominates.of_approx
#print axioms Dominates.of_target
end ADM.Quantum.Osgood

import TorusCanonicalSurfaceSeparated
import TorusCanonicalSuccessiveBase

/-! # Measuring the physical change left after an unobserved graph intervention -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

namespace Back
open Successive (fork fork_plus fork_minus Complete fork_complete outcome)
open Pair.Sample (ev)
variable {U V : End} {ω ζ : ℂ} {x : ↥neutral}

/-- Measured by the two real quadratures below. -/
def characteristic (U : End) (x : ↥neutral) : ℂ := ⟪x,U x⟫_ℂ

def first (U V : End) := Causal.arm U V Complex.I

/-- The order ports are left unread. No conditional normalization is applied. -/
def discarded (U V : End) (x : ↥neutral) : ℂ :=
  ∑ i, characteristic U (first U V i x)

theorem scaled (hu : U ∈ unitary End) (hz : ‖ζ‖ = 1) : ζ • U ∈ unitary End := by
  have h₁ := (unitary.mem_iff.mp hu).1
  have h₂ := (unitary.mem_iff.mp hu).2
  rw [unitary.mem_iff,star_smul,Complex.star_def]
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
      map_smul,smul_smul,mul_comm ζ,Complex.conj_mul',hz,Complex.ofReal_one,one_pow,one_smul]
    rw [← ContinuousLinearMap.mul_apply,h₁]
  · apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
      map_smul,smul_smul,Complex.conj_mul',hz,Complex.ofReal_one,one_pow,one_smul]
    rw [← ContinuousLinearMap.mul_apply,h₂]

theorem first_complete (hu : U ∈ unitary End) (hv : V ∈ unitary End) :
    Complete (first U V) :=
  (Causal.order_povm hu hv Complex.norm_I).total

/-- Physical joint instrument. Read only the second binary outcome. -/
def joint (U V : End) (ζ : ℂ) (ij : Fin 2 × Fin 2) : End :=
  fork (ζ • U) ij.2 * first U V ij.1

theorem joint_complete (hu : U ∈ unitary End) (hv : V ∈ unitary End)
    (hz : ‖ζ‖ = 1) : Complete (joint U V ζ) :=
  (first_complete hu hv).thenDo (fork_complete (scaled hu hz))

/-- Signed probability difference for the two outcomes, measurable at ζ=1 and
ζ=-i for the real and imaginary parts of the characteristic. -/
theorem read (U : End) (ζ : ℂ) (x : ↥neutral) :
    ev x (outcome (fork (ζ • U)) 0) - ev x (outcome (fork (ζ • U)) 1) =
      (ζ * characteristic U x).re := by
  rw [Successive.born,Successive.born,fork_plus,fork_minus,norm_smul,norm_smul,
    mul_pow,mul_pow,norm_div,norm_one,Complex.norm_ofNat,norm_add_sq (𝕜:=ℂ),
    norm_sub_sq (𝕜:=ℂ),ContinuousLinearMap.smul_apply,inner_smul_right]
  unfold characteristic
  simp only [RCLike.re_to_complex]
  ring

theorem read_after (U V : End) (ζ : ℂ) (x : ↥neutral) :
    (∑ i, ev x (outcome (joint U V ζ) (i,0))) -
    (∑ i, ev x (outcome (joint U V ζ) (i,1))) = (ζ * discarded U V x).re := by
  rw [discarded,Finset.mul_sum,Complex.re_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← read,Successive.born,Successive.born,Successive.born,Successive.born]
  rfl

#print axioms joint_complete
#print axioms read
#print axioms read_after
end Back
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface

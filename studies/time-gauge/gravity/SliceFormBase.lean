import SliceStone
import SliceShiftEnergyDense

/-! # Energy of short-time averages and inverse unitary pulses -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {W R Y : Op E} {c δ r t a b : ℝ} {x y : E}

namespace GroupLaw

/-- The natural domain of the unbounded generator. -/
lemma domain_dense (hu : GroupLaw U) : Dense (domain U : Set E) :=
  orbit_dense U hu.joint hu.zero hu.add 0

/-- K is the generator with U'(t) = -i U(t) K. -/
def generator (hu : GroupLaw U) : Hamiltonian E := hu.hamiltonian hu.domain_dense

/-- Lower bound in frequency units. -/
def Lower (U : ℝ → Op E) (c : ℝ) :=
  ∀ x : ↥(domain U), c * ‖x.val‖^2 ≤ (⟪x.val,energy U x⟫_ℂ).re

def form (U : ℝ → Op E) (c : ℝ) (x : ↥(domain U)) :=
  (⟪x.val,energy U x⟫_ℂ).re - c * ‖x.val‖^2

/-- At positive scales this is the actual shifted energy of the
short-time average, defined on every vector. -/
def avgForm (U : ℝ → Op E) (c : ℝ) (x : E) (δ : ℝ) :=
  (-2/δ^2) * (∫ s in (0:ℝ)..δ, (⟪x,U s x⟫_ℂ).im) -
    c * ‖orbitAverage U x δ‖^2

/-- Inverse unitary pulses. -/
structure Pulse (W R : Op E) : Prop where
  left : R * W = 1
  right : W * R = 1
  inner : ∀ x y, ⟪W x,W y⟫_ℂ = ⟪x,y⟫_ℂ

/-- Small-time back-action condition. -/
def Quiet (U : ℝ → Op E) (W R : Op E) :=
  Tendsto (fun t : ℝ => ‖R * (U (-t) * W * U t) - U (-t) * W * U t * R‖ / t)
    (𝓝[>] 0) (𝓝 0)

end GroupLaw
#print axioms GroupLaw.domain_dense

end ADM.Slice

import SliceWeylFock

/-! # Six-graviton neutral encodings, abstract occupation interface -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Lift
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick.Infinite (neutral)

/-- No frequency ceiling or additional restriction on the original occupations.
The energy of an encoded occupation is measured relative to the common carrier. -/
structure Reserve (E : ℕ → Occ → Occ) : Prop where
  inj : ∀ R, Function.Injective (E R)
  zero : ∀ R μ, HasZero (E R μ) ↔ HasZero μ
  charge : ∀ R μ, Fock.charge (E R μ) = 0
  count : ∀ R μ, (E R μ).card = μ.card + 6
  limit : ∀ μ, Tendsto (fun R => total (E R μ) - 6 * (R:ℝ)) atTop (𝓝 (total μ))

def relative (E : ℕ → Occ → Occ) (R : ℕ) (μ : Occ) : ℝ := total (E R μ) - 6 * (R:ℝ)

namespace Reserve
variable {E : ℕ → Occ → Occ} (h : Reserve E)

include h in
theorem relative_limit : Tendsto (relative E) atTop (𝓝 total) :=
  tendsto_pi_nhds.mpr h.limit

include h in
theorem count_exact (R : ℕ) (μ : Occ) : (E R μ).card = μ.card + 6 := h.count R μ

end Reserve
#print axioms Reserve.relative_limit
end ADM.Slice.Tidal.Fock.Lift

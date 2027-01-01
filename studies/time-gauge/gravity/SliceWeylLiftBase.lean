import SliceWeylFock

/-! # Neutral encodings, abstract occupation interface -/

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

/-- The common energy offset and the number of carriers may both vary with scale. -/
structure Scheme where
  occupation : ℕ → Occ → Occ
  extra : ℕ → ℕ
  fee : ℕ → ℝ

instance : CoeFun Scheme (fun _ => ℕ → Occ → Occ) := ⟨Scheme.occupation⟩

/-- No frequency ceiling or additional restriction on the original occupations.
The energy of an encoded occupation is measured relative to the common carrier. -/
structure Reserve (E : Scheme) : Prop where
  inj : ∀ R, Function.Injective (E R)
  zero : ∀ R μ, HasZero (E R μ) ↔ HasZero μ
  charge : ∀ R μ, Fock.charge (E R μ) = 0
  count : ∀ R μ, (E R μ).card = μ.card + E.extra R
  limit : ∀ μ, Tendsto (fun R => total (E R μ) - E.fee R) atTop (𝓝 (total μ))

def relative (E : Scheme) (R : ℕ) (μ : Occ) : ℝ := total (E R μ) - E.fee R

namespace Reserve
variable {E : Scheme} (h : Reserve E)

include h in
theorem relative_limit : Tendsto (relative E) atTop (𝓝 total) :=
  tendsto_pi_nhds.mpr h.limit

include h in
theorem count_exact (R : ℕ) (μ : Occ) : (E R μ).card = μ.card + E.extra R := h.count R μ

end Reserve
#print axioms Reserve.relative_limit
end ADM.Slice.Tidal.Fock.Lift

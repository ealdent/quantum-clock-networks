import Formal.ClockReservoirAccuracy

/-!
Take an infimum over all finite reference spaces and
single commuting measurements. A supplied lower estimate
holds for the infimum without assuming it is attained.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Flag
variable (a : ℝ) (φ ψ : Source d) {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G)
variable {m : ℕ} [NeZero m] (ok : Meter m (Window d) → Prop)
def prices : Set ℝ :=
  {w | ∃ (Y : Type) (_ : Fintype Y) (r : Reference Y), r.variance = w ∧
     ∃ Q : Meter m (Window d), common a φ ψ P r Q ∧ ok Q}

theorem feasible (r : Reference Y) (Q : Meter m (Window d))
    (g : common a φ ψ P r Q) (j : ok Q) :
    r.variance ∈ prices a φ ψ P ok := ⟨Y,inferInstance,r,rfl,Q,g,j⟩

theorem priced : BddBelow (prices a φ ψ P ok) := by
  refine ⟨0,?_⟩
  rintro _ ⟨Y,inst,r,rfl,_⟩
  exact r.nonnegative

theorem sandwich (p : Offset.Top) (ε C U : ℝ) (i : 0 < ε)
    (t : ∃ w ∈ prices a φ ψ P ok, ε*w ≤ U)
    (f : ∀ (Z : Type) (_ : Fintype Z) (r : Reference Z) (Q : Meter m (Window d)),
      Apparatus.permitted r a φ ψ P Q → ok Q → C ≤ ε * Apparatus.width r p a) :
    C/ε - (a*p.level/2)^2 ≤ sInf (prices a φ ψ P ok) ∧
      sInf (prices a φ ψ P ok) ≤ U/ε := by
  obtain ⟨w,j,k⟩ := t
  constructor
  · apply le_csInf ⟨w,j⟩
    rintro _ ⟨Z,inst,r,rfl,Q,b,h⟩
    rw [sub_le_iff_le_add,div_le_iff₀ i,add_comm,mul_comm]
    exact f Z inst r Q (compatible a φ ψ P r Q b) h
  refine (csInf_le (priced a φ ψ P ok) j).trans ?_
  rw [le_div_iff₀ i,mul_comm]
  exact k

end ClockNetwork.Reservoir

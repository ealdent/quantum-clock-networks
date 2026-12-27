import Formal.ClockGroupedRealize

/-!
Use one ladder for each possible preparation energy. The reference,
including its Hamiltonian and state, depends on the coupling and the
ladder length alone.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Reservoir
abbrev Store (n : ℕ) := Rack (Fin 28) n
variable (n : ℕ) [NeZero n] (a : ℝ)
def reference : Reference (Store n) := bank n (Spectrum.scaledLevels a) (5*a/2)

omit [NeZero n] in
theorem dimension : Fintype.card (Store n) = n^28 := by simp [Store,Rack]

theorem variance : (reference n a).variance = spread n * (89*a^2) := by
  rw [reference,Reservoir.variance,Spectrum.centered]

theorem budget (m : ℕ) [NeZero m] :
    Reservoir.error n m * (reference n a).variance ≤ (5*m/14) * (89*a^2) := by
  rw [variance,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (product_bound n m) (by positivity)

variable (K F : Operator X)
variable (s : SymmetricOp K) (h : ∀ t, Spectrum.Level K t → ∃ i, t=Spectrum.levels i)
variable (f : SymmetricOp F) (w : Commute F K)
include s h f w

theorem fixed_law {m : ℕ} [NeZero m] (Q : ZMod m → Operator X)
    (p : POVM Q) (b : ∀ k, Commute F (Q k)) :
    implements (F+(a:ℂ) • K) (reference n a) (fun k => mixed m (quality n) (Q k)) :=
  measurement (a:=a) (fromLevels s Spectrum.ordered.injective h)
    (supply n (Spectrum.scaledLevels a) (5*a/2)) F f s w Q p b

end ClockNetwork.Grouped

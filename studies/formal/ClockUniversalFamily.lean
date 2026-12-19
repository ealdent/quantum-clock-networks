import Formal.ClockUniversalExtension

/-!
Classify the possible compressions for any list of
extra settings. The list need not be finite. Each wire
contributes its own support equalities.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable {I : Type} (d2 : 2 ≤ d) (L : Model d X Y) (α β : I → Source d)
variable (a : ∀ j, weight (α j) = 1) (b : ∀ j, weight (β j) = 1)
def fixed (T : Operator (Space d X × Y)) :=
  Effect T ∧ Sharp L T ∧ ∀ j, Commute (jointLaw L (α j) (β j)) T

def consistent (Q : Choice d → Operator Y) :=
  (∀ p, Effect (Q p) ∧ Commute L.ref (Q p)) ∧
    ∀ j, respects true (α j) Q ∧ respects false (β j) Q

include d2 a b in
theorem exact_tests (Q : Choice d → Operator Y) :
    (∃ T, fixed L α β T ∧ response L T = Q) ↔ consistent L α β Q := by
  constructor
  · rintro ⟨T,⟨e,t,c⟩,rfl⟩
    exact ⟨(sharp_iff L _ d2).mp ⟨T,e,t,rfl⟩,fun j =>
      ⟨along_rows d2 L T t _ _ (a j) (b j) e (c j),
        along_columns d2 L T t _ _ (a j) (b j) e (c j)⟩⟩
  rintro ⟨g,u⟩
  have m := fun p => (g p).2
  exact ⟨controlled Q X,⟨control_effect Q (fun p => (g p).1),
    sharp_control L Q m,fun j => extra L Q _ _ m (a j) (b j) (u j).1 (u j).2⟩,
    funext (control_initial L Q)⟩

variable (T : Operator (Space d X × Y)) (t : Sharp L T)
variable (e : Effect T) (f : Commute (jointLaw L (Offset.flat d) (Offset.flat d)) T)
include d2 t e f in
theorem combined (r s : Y → ℂ) {u v : Space d X → ℂ} (k : Within L u) (z : Within L v) :
    dot (product u r) (T (product v s)) = dot u v * dot r (response L T (0,0) s) := by
  rw [reads]
  apply factor d2 L T t r s _ k z
  intro p
  rw [block,← reads,← reads,one_extra d2 L T t _ _ flat_unit flat_unit e f flat_full flat_full]

end ClockNetwork.Universal

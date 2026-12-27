import ClockFlow.BypassPhase

/-! Requiring complete coherent comparison records gives the same
test. A single extra two-arm device is enough beyond the ordinary tests. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def normalizedAny (H : D → Operator I) (R U V : Operator I) :=
  ∀ (L : Type) [Fintype L] (F : L → Expression I), (∀ l, anyCount H (F l)) →
    (∀ X, allowed H X → complete (fun l => F l X)) →
      recordedState F U R=recordedState F V R

theorem normalizedAny.ordinary (h : normalizedAny H R U V) : normalizedSame H R U V :=
  fun L _ _ F k => h L F (fun i => (k i).adapt)

theorem normalizedAny.dark (h : normalizedAny H R U V) (v : allowed H V) (r : 0 ≤ R) :
    U*R=V*R := by
  have z : readout (arms V) U R false=readout (arms V) V R false := by
    rw [readout,readout,h Bool (arms V) (arms_adapt v) (fun _ u => arms_complete u.1 v.1)]
  rw [recorded_born,recorded_born] at z
  exact (dark_when_equal r).mp (z.trans ((dark_when_equal r).mpr rfl))

theorem normalized_any_criterion (u : allowed H U) (v : allowed H V)
    (r : 0 ≤ R) (w : R ∈ symmetries H) :
    normalizedAny H R U V ↔ allCounts H R U V := by
  constructor
  · intro h
    rw [any_grade u v r w,← linear_criterion u v r w,← normalized_criterion u v r w]
    exact ⟨h.ordinary,h.dark v r⟩
  intro h L _ F f _
  ext ⟨i,b⟩ ⟨j,c⟩ : 1
  rw [recordedState,recordedState,Order.archive_block,Order.archive_block,h _ _ (f b) (f c)]

theorem separated (u : allowed H U) (v : allowed H V) (r : 0 ≤ R) (w : R ∈ symmetries H) :
    ¬normalizedAny H R U V ↔ possibleSignal H R U V ∨ 0 < click V U R := by
  rw [normalized_any_criterion u v r w,both_tests u v r w]

end ClockFlow.Repeat

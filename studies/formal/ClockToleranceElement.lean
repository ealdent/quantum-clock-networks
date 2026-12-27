import Formal.ClockToleranceProbe

/-!
The initial commutator matrix is the oriented
difference of the response table on every row and
column of the grid. Nonneighbors have zero entry.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y))
variable (t : Sharp L T) (e : Apparatus.Effect T)
variable (r : Y → ℂ) (h : weight r = 1) (p : Choice d)
def gain := L.a / (d:ℝ)
def amount (f : Choice d → ℝ) (q w : Choice d) :=
  if adjacent q w then gain L * (f w-f q) else 0

omit [NeZero d] in
theorem coefficient (q w : Choice d) (a : q ≠ w) :
    link true q w (Offset.flat d) + link false q w (Offset.flat d) =
      if adjacent q w then -(1/(d:ℂ)) else 0 := by
  have z : q.1 ≠ w.1 ∨ q.2 ≠ w.2 :=
    or_iff_not_imp_left.mpr fun j k => a (Prod.ext (not_not.mp j) k)
  by_cases x : w.1=q.1
  · have y : w.2 ≠ q.2 := Ne.symm (z.resolve_left (not_not.mpr x.symm))
    simp [link,dialAt,adjacent,x,y,Ne.symm y,Offset.flat,amp_real,amp_norm]
  by_cases y : w.2=q.2
  · simp [link,dialAt,adjacent,x,y,Ne.symm x,Offset.flat,amp_real,amp_norm]
  simp [link,dialAt,adjacent,x,y,Ne.symm x,Ne.symm y]

include d2 t e in
theorem element (q w : Choice d) (a : q ≠ w) :
    dot (col L q start r) (residual L T (col L w start r)) =
    (amount L (outcome L T r) q w:ℂ) := by
  rw [residual,residual_entry d2 L T t e _ _ flat_unit flat_unit q w a r,coefficient _ _ a,
    amount,outcome,outcome,history_mean d2 L T t,history_mean d2 L T t]
  split
  · unfold gain
    push_cast
    ring
  simp

end ClockNetwork.Tolerance

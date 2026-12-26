import Formal.ClockUniversalWindow

/-!
Sharp tests suffice if the common detector has no direct
input signal at the initial word. Calibration to the last
flag and pointer implies that condition.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (L : Model d X Y) (T : Operator (Space d X × Y)) (r : Y → ℂ)
def blind :=
  ∀ p, mean T (col L p start r) = mean T (col L (0,0) start r)

theorem blind_of_window (M : Operator (Flag.Window d))
    (h : ∀ u, mean T (product u r) = mean (Flag.lift M X) u) :
    blind L T r := by
  intro p
  rw [col,col,h,h,mean,mean,window_value,window_value]

theorem real_value (e : SymmetricOp T) (u : Space d X × Y → ℂ) :
    (mean T u:ℂ) = dot u (T u) := by
  rw [mean,Complex.re_eq_add_conj,dual,← e]
  ring

theorem blind_start (e : SymmetricOp T) (h : blind L T r) :
    sameStart L T r r := by
  intro p
  rw [block,entry,entry,← real_value _ e,← real_value _ e,h]

variable (d2 : 2 ≤ d) (t : Sharp L T)
include d2 t
theorem no_signal (e : SymmetricOp T) (h : blind L T r)
    {u : Space d X → ℂ} (v : Within L u) (w : weight u = 1) :
    mean T (product u r) = mean T (col L (0,0) start r) := by
  rw [mean,factor d2 L T t r r (blind_start L T r e h) v v,dot_self,w,Complex.ofReal_one,one_mul]
  rfl

theorem window_blind (e : SymmetricOp T) (M : Operator (Flag.Window d))
    (h : ∀ u, mean T (product u r) = mean (Flag.lift M X) u)
    {u : Space d X → ℂ} (v : Within L u) (w : weight u = 1) :
    mean (Flag.lift M X) u = mean M (Flag.idle d) := by
  rw [← h,no_signal L T r d2 t e (blind_of_window L T r M h) v w,col,h,mean,window_value]
  rfl

end ClockNetwork.Universal

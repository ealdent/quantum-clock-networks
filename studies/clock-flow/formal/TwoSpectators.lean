import ClockFlow.Spectator
import ClockFlow.CircularData
import ClockFlow.TransferError

/-! Finite moment conditions in the circular representation imply
a uniform bound on the logarithmic calibration. -/
noncomputable section
namespace ClockFlow.Calibration
open Golden MeasureTheory
variable {D ε W x y u v a b r : ℝ}

theorem two_spectators {f T V : ℝ → ℝ}
    (g : Ratio a) (k : Rate f) (unit : f 1 = 1)
    (p : ∀ u, T (f u) = f (u+a)) (q : ∀ u, V (f u) = f (u-1))
    (h : CircleData T (f a) ε) (j : CircleData V (-1) ε)
    (w : Accuracy ε r) (d : |x| ≤ a+1) :
    |f x-x| ≤ 12000*r^2 := by
  have m {L : ℝ → ℝ} {s : ℝ} (l : ∀ u, L (f u) = f (u+s)) : Monotone L := by
    intro u v e
    obtain ⟨y,rfl⟩ := k.onto u
    obtain ⟨z,rfl⟩ := k.onto v
    rw [l,l]
    exact k.mono.monotone (add_le_add (k.mono.le_iff_le.mp e) le_rfl)
  have z : PairRead f T V a (f a) :=
    ⟨unit,k.origin,rfl,k.cont,k.mono,m p,m (s := -1) q,p,q⟩
  have u := z.stability g w (h.survey w.nonneg) (j.survey w.nonneg)
    (show Band a |x| from ⟨abs_nonneg x,d⟩)
  rcases le_total 0 x with t|t
  · rwa [abs_of_nonneg t] at u
  · rwa [abs_of_nonpos t,k.odd,neg_sub_neg,abs_sub_comm] at u

end ClockFlow.Calibration

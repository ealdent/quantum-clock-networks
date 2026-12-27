import Formal.ClockEventLagUpper

/-!
A direct question about the offset has exactly the
same density along every line. Bound its full cost,
then dilute it by a constant coin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (L : Model d X Y) (S : Finset (ZMod d))
local notation "ρ" => fraction d S.card
theorem lag_lines : lines (answers S) (spread ρ) := by
  intro i x u
  let f := fun j => answers S (arrange i j x)
  have g : bit f := fun _ => lag_bit _ _
  have m : ∑ j, f j = (d:ℝ) * ρ := by
    cases i
    · exact (same_density S).2 x
    exact (same_density S).1 x
  rw [← at_fraction f g _ m]
  exact line_bound f ρ u

theorem lag_cost :
    Witness.BoundedBy (Tolerance.residual L (dialTest (answers S) X Y)) (fee L ρ ^ 2) := by
  have i := interval (show S.card ≤ d by simpa [ZMod.card] using card_le_univ S)
  rw [fee_sq L _ (mul_nonneg i.1 (sub_nonneg.mpr i.2))]
  exact lift_bound L _ _ (fun l u => every_slice _ u (lag_lines S) l)

variable (f : Choice d → ℝ) (t c : ℝ)
def blend (q : Choice d) := t * f q + (1-t) * c
omit [NeZero d] [Fintype X] [Fintype Y] in
theorem blend_test :
    dialTest (blend f t c) X Y = (t:ℂ) • dialTest f X Y + (↑((1-t)*c):ℂ) • 1 := by
  apply LinearMap.ext
  intro u
  funext z
  simp only [test_value,blend,Complex.ofReal_add,Complex.ofReal_mul,
    LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]

theorem blend_defect (u : Space d X × Y → ℂ) :
    Tolerance.residual L (dialTest (blend f t c) X Y) u =
      (t:ℂ) • Tolerance.residual L (dialTest f X Y) u := by
  rw [blend_test,Tolerance.residual,Tolerance.residual,defect,defect]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    LinearMap.sub_apply,Module.End.mul_apply,map_add,map_smul,smul_sub]
  abel

end ClockNetwork.Event

import Formal.ClockCloningExposed

/-!
At optimum both central columns have norm one. Their combined load fixes the total scale of the allowed shift coefficients.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Unique

open Operational

def load (F : J → Matrix3 d) (i : ZMod d) := ∑ r, column (F r) i
def power (F : J → Matrix3 d) (a : ℝ) (s : Shift d) := ∑ r, (packet (F r) s).scale a

variable {F : J → Matrix3 d}

theorem amount (h : 0 ≤ a) (e : Line F a) :
    Ensemble.amount (pieces F) = (∑ s, power F a s) * volume d a := by
  rw [Ensemble.amount,Fintype.sum_prod_type]
  simp only [pieces,fun r s => (packet (F r) s).full h (e r s),← sum_mul,power]
  rw [sum_comm]

theorem combined (h : 0 ≤ a) (e : Line F a) :
    load F (center d) + load F (upper d) = (∑ s, power F a s) * Cloning.peak d a := by
  simp only [load,← sum_add_distrib,← partition,power,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun r _ =>
    Piece.central_load _ h (e r s)

theorem budget (h : 0 ≤ a) (g : Optimal F a) :
    (∑ s, power F a s) * Cloning.peak d a = 2 := by
  have f := on_line h g
  apply le_antisymm
  · rw [← combined h f,load,load]
    linarith [columns F g.contract (center d),columns F g.contract (upper d)]
  have t := g.probability
  rw [acceptance_eq,Ensemble.probability,amount h f,Cloning.success,
    div_le_div_iff_of_pos_right (Ensemble.dp d),div_le_iff₀ (peak_pos h)] at t
  apply le_of_mul_le_mul_right _ (volume_pos (d:=d) h)
  exact t.trans_eq (by ring)

theorem saturated (h : 0 ≤ a) (g : Optimal F a) :
    load F (center d) = 1 ∧ load F (upper d) = 1 := by
  have k := combined h (on_line h g)
  rw [budget h g] at k
  have t (i) : load F i ≤ 1 := columns F g.contract i
  constructor <;> linarith [t (center d),t (upper d)]

theorem dark (h : 0 ≤ a) (e : Line F a) {s : Shift d} (l : s ≠ shiftAt d false)
    (u : s ≠ shiftAt d true) : power F a s = 0 := by
  refine sum_eq_zero fun r _ => ?_
  have z : (packet (F r) s).drift a = 0 := by
    by_contra t
    exact u ((necessary h e r t).resolve_left l)
  rw [Piece.scale,z,map_zero]

end Unique

end ClockNetwork.Cloning

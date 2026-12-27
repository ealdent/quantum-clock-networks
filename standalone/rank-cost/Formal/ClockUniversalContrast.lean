import Formal.ClockUniversalColumns

/-!
Contrasting two sharp interventions diagonalizes a
readiness test. A common observable has no matrix elements
between cells carrying different values of this test.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection
def mark (i : Bool) (x : ZMod d) (p : Choice d) (l : Flags) : ℝ :=
  if Offset.ready i l ∧ dialAt i p ≠ x then 1 else 0

def splitValue (i : Bool) (x y : ZMod d) (p : Choice d) (l : Flags) :=
  mark i x p l - mark i y p l

variable (L : Model d X Y) (T : Operator (Space d X × Y))

theorem fixed_value (i : Bool) (x y : ZMod d) (p : Choice d) (l : Flags) (r : Y → ℂ) :
    change i (Meter.ket x) (Meter.ket y) (col L p l r) =
      (splitValue i x y p l:ℂ) • col L p l r := by
  rw [change,col,tensor_left,LinearMap.sub_apply,apply_sharp,apply_sharp,splitValue,
    mark,mark]
  funext t
  split_ifs <;> simp [Apparatus.product]

theorem transfer {D : Type} [Fintype D] {H V : Operator D}
    (h : SymmetricOp H) (g : Commute H V) (u v : D → ℂ) :
    dot (H u) (V v) = dot u (V (H v)) := by
  rw [← h,commute_apply _ _ g]

variable (t : Sharp L T)
include t
theorem disjoint (i : Bool) (x y : ZMod d) (p q : Choice d) (l m : Flags)
    (n : splitValue i x y p l ≠ splitValue i x y q m) (r s : Y → ℂ) :
    entry L T p q l m r s = 0 := by
  have g := subtract_commutes L T _ _ _ (t i x) (t i y)
  have w := transfer (change_herm i _ _) g (col L p l r) (col L q m s)
  rw [fixed_value,fixed_value,map_smul,dot_scale_l,dot_scale_r,Complex.conj_ofReal] at w
  exact (mul_eq_mul_right_iff.mp w).resolve_left (by exact_mod_cast n)

end ClockNetwork.Universal

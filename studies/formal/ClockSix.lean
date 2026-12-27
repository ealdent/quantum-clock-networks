import Formal.ClockPayloadNoise
import Formal.ClockOrderLimit
import Formal.ClockFreeGap

/-!
Six-site instantiations on a four-color ring. Both preparations exist
without selecting a unique ground ray. These scores have no bearing on
the number of shared pairs needed for phase readout.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Six

open Token Circle
open scoped Real
local instance : Fact (2 < 6) := ⟨by decide⟩

def payload : Fresh.Psi 6 4 := Fresh.ideal (fair _) (Wall.plain 6 4)
def adjacent := Fresh.setup (q:=4) (0 : ZMod 6) (Fresh.best 6)

def alternating := OrderBell.standard 6 ⟨3,rfl⟩
def order : OrderBell.Wave 6 4 := Wall.ground (fixed (graph 6)) 4
def labs := OrderBell.setup (q:=4) alternating OrderBell.equalAxes

theorem payload_test :
    weight payload = 1 ∧ Fresh.localEnergy (fair _) payload = 0 ∧
    Bell.score adjacent payload = 2+5/24*(√5-2) ∧
    Fresh.after 0 (Fresh.best 6) payload Fresh.order = Bell.score adjacent payload := by
  have k : ((6:ℕ):ZMod 4) ≠ 0 := by decide
  have p := Fresh.explicit_state k
  refine ⟨p.1,p.2,?_,Fresh.preserved ..⟩
  rw [adjacent,payload,Fresh.score_ground _ _ k _ p.1 p.2,Fresh.best_score,Fresh.six]

theorem prepared {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]
    {B : Type} [Fintype B] (f : Policy (graph n) B) (e : (n:ZMod q) ≠ 0) :
    ∀ I : Fintype (Wall.Space n q B), @weight _ I (Wall.ground f q) = 1 ∧
      Wall.energy f (Wall.ground f q) = 0 ∧ Wall.H f (Wall.ground f q) = Wall.ground f q := by
  let std : Fintype (Wall.Space n q B) := inferInstance
  intro I
  have h := Subsingleton.elim I std
  subst I
  exact Wall.minimizes f e

theorem order_test :
    weight order = 1 ∧ Wall.energy (fixed (graph 6)) order = 0 ∧
    Wall.H (fixed (graph 6)) order = order ∧
    Bell.score labs (OrderBell.attach order) = 3*√2/2 ∧
    OrderBell.washed order alternating OrderBell.equalAxes = 7*√2/8 := by
  have k : ((6:ℕ):ZMod 4) ≠ 0 := by decide
  have p := prepared (fixed (graph 6)) k (inferInstance : Fintype (OrderBell.StateSpace 6 4))
  refine ⟨p.1,p.2.1,p.2.2,?_,?_⟩
  · rw [labs,order,OrderBell.exact_score _ k _ p.2.1 p.1,OrderBell.six]
  rw [order,OrderBell.erased _ _ k ((Wall.zero _ k _).mp p.2.1).1,
    (OrderBell.components _ k _ p.2.1).1]
  change 2 * (_ * (_ * weight (Wall.ground (fixed (graph 6)) 4))) = _
  rw [p.1]
  norm_num [OrderBell.equalAxes,OrderBell.zzRate,Circle.multiplicity,Nat.choose]
  ring

theorem both_violate : 2 < Bell.score adjacent payload ∧
    2 < Bell.score labs (OrderBell.attach order) := by
  rw [payload_test.2.2.1,order_test.2.2.2.1,← Fresh.six,← OrderBell.six]
  exact ⟨Fresh.violation (by decide),OrderBell.from_six le_rfl⟩

end ClockNetwork.Six

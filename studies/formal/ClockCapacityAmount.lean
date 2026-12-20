import Formal.ClockCapacityArray

/-!
A normalized last coordinate uses ordinary nonnegative digits.
Reverse the first three individual entries and the first quintic.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Capacity
open Readout Resonance Register Offset Apparatus

open Compressed Grouped

namespace Choice
variable {n : ℕ} (c : Choice n)
def amount :=
  5*(n-1-c.a.val)+3*(n-1-c.b.val)+(n-1-c.c.val)+c.d.val+3*c.e.val+
    c.b0.2.val+c.b1.2.val+(widthOf c.b2.1-c.b2.2.val)+c.b3.2.val+
    2*c.b4.2.val+c.b5.2.val

theorem coin :
    coins c.array = c.d.val+3*(c.e.val:ℤ)-(5*c.a.val+3*c.b.val+c.c.val) := by rfl

theorem reach : extra c.array = (c.amount:ℤ) := by
  have a := c.a.isLt
  have b := c.b.isLt
  have d := c.c.isLt
  have u := c.b2.2.isLt
  rw [Compressed.separate,coin,form]
  unfold Compressed.level amount
  rw [get0,get1,get2,get3,get4,get5]
  dsimp only
  omega

theorem recorded {x : Forms n} (k : Fin (space x + 1))
    (s : x = (c.b0.1,c.b1.1,c.b2.1,c.b3.1,c.b4.1,c.b5.1)) (e : c.amount = k.val) :
    record c.array = ⟨x,k⟩ := by
  refine Sigma.ext (c.form.trans s.symm) ?_
  have f {a b : ℕ} (w : a=b) (u : Fin a) (v : Fin b) (d : u.val=v.val) : HEq u v := by
    subst b
    exact heq_of_eq (Fin.ext d)
  apply f (congrArg (fun z => space z+1) (c.form.trans s.symm))
  change (extra c.array).toNat = k.val
  rw [reach,e,Int.toNat_natCast]
end Choice

end ClockNetwork.Capacity

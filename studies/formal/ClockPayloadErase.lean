import Formal.ClockBellLimit
import Formal.ClockWallUniform

/-!
The payload test cannot certify a superposition of orders. Even an
environment that records the full activity pattern, every arrow and
all colors leaves the score unchanged. This holds on faulty words too.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Intervention
variable (i : ZMod n) (v : Axes) (u : Psi n q)
variable {L : Type} [Fintype L] (label : Basis n q → L)

def conditioned (l : L) := blockOf (fun z => label z = l) u
def after := ∑ l, Bell.score (setup i v) (conditioned u label l)

theorem select :
    after i v u label = 2 * ∑ z, (conj (u z) *
      term i v (conditioned u label (label z)) z).re := by
  simp only [after,score_eq,← mul_sum]
  congr 1; rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (label z)]
  · rw [show conditioned u label (label z) z = u z from if_pos rfl]
  · intro l _ k
    rw [show conditioned u label l z = 0 from if_neg k.symm,map_zero,zero_mul,Complex.zero_re]
  simp

def order (z : Basis n q) :=
  (z.1,fun j => decide (z.2 j = none),fun j k => decide (sees z.2 j k))

omit [NeZero q] in
theorem order_first (z : Basis n q) : order (sendFlip i z) = order z := by
  simp [order,sendFlip]

omit [NeZero q] in
theorem order_second (z : Basis n q) : order (readFlip i z) = order z := by
  simp [order,readFlip]

theorem preserved : after i v u order = Bell.score (setup i v) u := by
  rw [select,score_eq]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  simp only [term,conditioned,blockOf,order_first,order_second,if_true]

theorem explicit_state (e : (n:ZMod q) ≠ 0) :
    weight (ideal (fair _) (Wall.plain n q)) = 1 ∧
    localEnergy (fair _) (ideal (fair _) (Wall.plain n q)) = 0 := by
  refine ⟨ideal_unit _ e _ Wall.plain_unit,?_⟩
  rw [← physical,ideal,sheet_energy _ e]
  simp [Wall.kinetic,Wall.delta,Wall.plain,weight]

end ClockNetwork.Fresh

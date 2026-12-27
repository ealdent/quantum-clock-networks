import Formal.ClockWitnessBundle

/-!
The most general tag attached to a common reading can be a
different memory vector at each tick. Change bases on both
clocks without assuming orthogonality or equal tag norms.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (w : Tags d Y)

def grid : Family (ZMod d × ZMod d) (X × X) where
  vec z := pairWave (A.vec z.1) (B.vec z.2)
  orth i j := by
    rw [pair_dot,A.orth,B.orth]
    by_cases x : i.1 = j.1 <;> by_cases y : i.2 = j.2 <;> simp [Prod.ext_iff,x,y]

def matched := togetherFamily (direct A) (inverse B)
def state := bundle (matched A B) w

def block (w : Tags d Y) (z : ZMod d × ZMod d) := amp d • change w (z.1-z.2)

theorem state_mass : weight (state A B w) = mass w :=
  bundle_mass _ _

theorem four_product (t i j : ZMod d) :
    four t i * four (-t) j = amp d * four (i-j) t := by
  rw [four,four,four,neg_mul,sub_eq_add_neg,add_mul,neg_mul,mul_comm i t,
    mul_comm j t,phase_add]
  ring

omit [Fintype Y] in
theorem energy_form : state A B w = bundle (grid A B) (block w) := by
  funext z
  change (∑ t, w t z.2 * (expand A.vec (four t) z.1.1 * expand B.vec (four (-t)) z.1.2)) = _
  have h (t : ZMod d) :
      w t z.2 * (expand A.vec (four t) z.1.1 * expand B.vec (four (-t)) z.1.2) =
        ∑ i, ∑ j, (amp d * (four (i-j) t * w t z.2)) * (A.vec i z.1.1 * B.vec j z.1.2) := by
    rw [expand,expand,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    linear_combination w t z.2 * A.vec i z.1.1 * B.vec j z.1.2 * four_product t i j
  simp only [h]
  rw [sum_comm,bundle,expand,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [grid,pairWave,block,Pi.smul_apply,smul_eq_mul,change,expand,mul_sum,sum_mul]

end ClockNetwork.Witness

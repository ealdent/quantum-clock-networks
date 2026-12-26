import Formal.ClockRadialField
import Formal.ClockCloseness

/-!
Every input and record event has a uniform stability estimate on the
unrestricted product basis. Even the rule for scoring multiple walls
can be arbitrary. No uniqueness of the ground state is assumed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Intervention
variable {B : Type} [Fintype B] (F : Board (graph n) B) (h : Program.Field (ZMod n))
variable (e : (n:ZMod q) ≠ 0) (u : Wave n q B)
variable (P : (ZMod n → Bool) → State (graph n) B → Prop)
variable (Q : (ZMod n → Bool) → Space n q B → Prop)

def report (u : Wave n q B) (Q : (ZMod n → Bool) → Space n q B → Prop) :=
  ∑ p, ∑ z, if Q p z then Complex.normSq (u p z) else 0

theorem complementary :
    report u Q + report u (fun p z => ¬ Q p z) = mass u := by
  simp only [report,mass,weight,← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun z _ => ?_
  by_cases k : Q p z <;> simp [k]

variable (same : ∀ p a (c : ZMod q), Q p (put c a) ↔ P p a)
include e same

theorem part_le :
    hit (Function.uncurry P) (pack (radial u)) ≤ report u Q := by
  rw [hit,Fintype.sum_prod_type]
  simp only [Function.uncurry,pack,radial,report]
  refine sum_le_sum fun p _ => le_trans ?_ (fiber_le e (fun z =>
    if Q p z then Complex.normSq (u p z) else 0) (fun _ => by dsimp only; split <;> simp [Complex.normSq_nonneg]))
  refine sum_le_sum fun a _ => ?_
  simp only [same,reduced_sq]
  by_cases a1 : P p a <;> simp [a1]

def amplification (n : ℕ) := branchFactor n (max 1 (baseRate n)⁻¹)

theorem accuracy (unit : mass u = 1) :
    (Program.prob F h P - report u Q)^2 ≤ amplification n * joint F h u := by
  have s : 1 ≤ max 1 (baseRate n)⁻¹ := le_max_left ..
  have t : 1 ≤ amplification n := branch_ge n s
  have r := part_le e u (fun p a => ¬ P p a) (fun p z => ¬ Q p z)
    (fun p a c => not_congr (same p a c))
  have k := program_event F (absolute h) (radial u) P s (le_max_right ..)
    (part_le e u P Q same) (r.trans_eq (eq_sub_of_add_eq' ((complementary u Q).trans unit)))
  rw [absolute_law] at k
  refine k.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (reduce_joint F h e u)
    (zero_le_one.trans t)))
  rw [mul_add,unit]
  exact add_le_add (le_mul_of_one_le_left (sub_nonneg.mpr ((subnormalized e u).trans_eq unit)) t)
    le_rfl

theorem visible_ground (unit : mass u = 1) (z : joint F h u = 0) :
    report u Q = Program.prob F h P := by
  have k := accuracy F h e u P Q same unit
  rw [z,mul_zero] at k
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (k.antisymm (sq_nonneg _)))).symm

end ClockNetwork.Wall

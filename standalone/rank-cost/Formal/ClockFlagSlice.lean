import Formal.ClockFlagWindow

/-!
Group the physical amplitudes by the variables the
observer cannot access. Only the final pair of words
has the same hidden coordinates on both sides of the write.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

def part (u : Space d X → ℂ) (p : Choice d) (a b : Bool) (z : X × X) (j : Window d) :=
  u (p,(a,b,j.1),z,j.2)

def packetAt (p : Choice d) (a b : Bool) :=
  if a ∧ b then tag 1 (p.1-p.2) else idle d

variable (A B : Family (ZMod d) X) (w : Offset.Policy d)
variable (p : Choice d) (a b : Bool) (z : X × X)
theorem slices :
    part (encode A B w) p a b z =
      (amp 5*w p*(offsets A B).vec (lag p (a,b,false)) z) • packetAt p a b := by
  funext j
  rcases j with ⟨c,i⟩
  cases a <;> cases b <;> cases c <;>
    simp [part,encode,answer,valid,signal,Offset.attach,Offset.record,lag,packetAt,tag,idle,packet,
      mul_assoc]

def localSum (f : (Window d → ℂ) → ℝ) (u : Space d X → ℂ) :=
  ∑ p, ∑ a, ∑ b, ∑ z, f (part u p a b z)

theorem partition {R : Type} [AddCommMonoid R] (f : Space d X → R) :
    (∑ t, f t) = ∑ p, ∑ a, ∑ b, ∑ z : X × X, ∑ j : Window d, f (p,(a,b,j.1),z,j.2) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_comm

theorem norm_partition (u : Space d X → ℂ) :
    localSum weight u = weight u := (partition (fun t => Complex.normSq (u t))).symm

end ClockNetwork.Flag

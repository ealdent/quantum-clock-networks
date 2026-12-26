import Formal.ClockInterveneFrontierTerminal

/-! Both observers can store the optimal records simultaneously. The global writer factors into two local, conserving, self-inverse unitaries even away from the blank input. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
namespace Pointer
def flip (b : X) : X → Equiv.Perm X := fun r => Equiv.swap b r
def together (b : Duo X) : Duo X → Equiv.Perm (Duo X) :=
  fun r => Equiv.prodCongr (flip b.1 r.1) (flip b.2 r.2)

theorem twice (b r x : X) : flip b r (flip b r x) = x :=
  Equiv.swap_apply_self _ _ _

theorem reset (b r x : Duo X) : together b r (together b r x) = x :=
  Prod.ext (twice _ _ _) (twice _ _ _)

theorem enable (b r : Duo X) : together b r b = r :=
  Prod.ext (Equiv.swap_apply_left _ _) (Equiv.swap_apply_left _ _)

variable [Fintype X] (G : X → ℝ) (b : Duo X)

theorem sharp_local {f : Table X} (a : Renew.Frame f) : Sharp (localTest f a) := by
  intro r s i j
  have t := Renew.projectors a j i s r
  convert t using 1
  · exact sum_congr rfl fun z _ => by simp only [localTest,outer,Renew.measure]; ring
  by_cases e : r = s
  · simp [e,localTest,outer,Renew.measure,mul_comm]
  simp [e,Ne.symm e]

def pair := write (detector G) (together b)

theorem factors (u v : Duo X × Duo X) :
    pair G b u v =
    write (lina G) (flip b.1) (u.1.1,u.2.1) (v.1.1,v.2.1) *
    write (maxLab G) (flip b.2) (u.1.2,u.2.2) (v.1.2,v.2.2) := by
  simp only [pair,write,Fintype.sum_prod_type,together,Equiv.prodCongr_apply,
    Prod.ext_iff,product_read,Fintype.sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> first | tauto | simp

theorem both_local :
    Renew.Frame (write (lina G) (flip b.1)) ∧ Renew.Frame (write (maxLab G) (flip b.2)) ∧
    Invariant (fun i => G i.1) (write (lina G) (flip b.1)) ∧
    Invariant (fun i => G i.1) (write (maxLab G) (flip b.2)) :=
  ⟨unitary _ _ (sharp_local (frame G)) (twice _),
    unitary _ _ (sharp_local (reflected (frame G))) (twice _),
    neutral _ _ (fixed_lina G),neutral _ _ (fixed_max G)⟩

theorem unchanged_energy :
    Invariant (fun u => first G u.1) (pair G b) := by
  intro i j h
  rw [factors]
  by_cases t : G i.1.1 = G j.1.1
  · have v : G i.1.2 ≠ G j.1.2 := by
      intro e
      exact h (by simp [first,sumLaw,t,e])
    rw [(both_local G b).2.2.2 (i.1.2,i.2.2) (j.1.2,j.2.2) v,mul_zero]
  rw [(both_local G b).2.2.1 (i.1.1,i.2.1) (j.1.1,j.2.1) t,zero_mul]

theorem joint_sharp : Sharp (detector G) := by
  intro r s i j
  by_cases h : r = s <;> simpa [h] using projective G r s i j

theorem self_inverse (R : Table ((Duo X × Duo X) × I)) :
    Renew.act (pair G b) (Renew.act (pair G b) R) = R :=
  erase (detector G) (together b) (joint_sharp G) (reset b) R
def reported [Fintype I] (α : ℝ) (R : Table (Duo X × I)) :=
  ∑ r, points G α r * (total (pointer
    (finish (detector G) (together b) b R) r)).re

theorem deferred [Fintype I] (α : ℝ) (R : Table (Duo X × I)) :
    reported G b α R = (weight (left R) (test G α)).re := by
  rw [reported,test,expectation]
  exact sum_congr rfl fun r _ => congrArg (points G α r * ·)
    (records (detector G) (together b) (joint_sharp G) (enable b) R r)

theorem stored [Fintype A] [Fintype B] [Fintype I]
    {h : A → ℝ} {k : B → ℝ} (p : Function.Injective h) (q : Function.Injective k)
    (b : Duo (A × B)) {α : ℝ} (v : 0 ≤ α) (R : Table (Joint A B × I)) :
    (allowed h k (left R) → reported (sumLaw h k) b α R ≤ α) ∧
    (left R = signal (A × B) →
      IsGreatest (achievable h k α) (reported (sumLaw h k) b α R)) := by
  rw [deferred]
  constructor
  · exact guarantee p q v _
  intro e
  rw [e,attains]
  exact optimal p q v

end Pointer
end Frontier

end ClockNetwork.Intervene.Visibility

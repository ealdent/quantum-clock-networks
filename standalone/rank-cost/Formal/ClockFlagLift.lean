import Formal.ClockFlagSeparation

/-!
Lift an arbitrary operator on the last flag and pointer
by the identity on everything else. This operation never
changes the free energy of the two banks.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate

variable (M : Operator (Window d))
def lift (X : Type) : Operator (Space d X) where
  toFun u t := M (part u t.1 t.2.1.1 t.2.1.2.1 t.2.2.1) (t.2.1.2.2,t.2.2.2)
  map_add' u v := by
    funext t
    change M (_ + _) _ = M _ _ + M _ _
    rw [map_add,Pi.add_apply]
    rfl
  map_smul' c u := by
    funext t
    change M (c • _) _ = c*M _ _
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    rfl

omit [Fintype X] [NeZero d] in
theorem local_action (u : Space d X → ℂ) (p : Choice d) (a b : Bool) (z : X × X) :
    part (lift M X u) p a b z = M (part u p a b z) := rfl

theorem inner_partition (u v : Space d X → ℂ) :
    dot u v = ∑ p, ∑ a, ∑ b, ∑ z, dot (part u p a b z) (part v p a b z) :=
  partition (fun t => conj (u t)*v t)

theorem lift_symmetric (h : SymmetricOp M) : SymmetricOp (lift M X) := by
  intro u v
  rw [inner_partition,inner_partition]
  simp only [local_action,h _ _]

theorem free (G : Operator (X × X)) :
    Commute (lift M X) (liftDevice (Witness.joined G 0)) := by
  apply LinearMap.ext
  intro u
  funext t
  rcases t with ⟨p,⟨a,b,c⟩,z,j⟩
  simp only [Module.End.mul_apply,lift,LinearMap.coe_mk,AddHom.coe_mk]
  unfold part
  simp only [liftDevice,held,left_op]
  exact interchange M G (fun i x => u (p,(a,b,i.1),x,i.2)) (c,j) z

end ClockNetwork.Flag

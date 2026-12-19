import Formal.ClockFlagOperator

/-!
The observer's two registers do not enter either private
source test. Regroup the output labels of a test to expose
the same final flag and pointer factor.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
abbrev Wires (d : ℕ) (X : Type) := Bool × Bool × ZMod d × (X × X) × ZMod d

def pack : Wires d X × Window d ≃ LocalLabels d X where
  toFun
    | ((a,b,y,z,x),c,j) => ((a,b,c),y,(z,j),x)
  invFun
    | ((a,b,c),y,(z,j),x) => ((a,b,y,z,x),c,j)
  left_inv _ := rfl
  right_inv _ := rfl

def sourcePart (u : LocalLabels d X → ℂ) (w : Wires d X) (j : Window d) := u (pack (w,j))

variable (M : Operator (Window d))

def onOutput (X : Type) : Operator (LocalLabels d X) where
  toFun u t := M (sourcePart u (pack.symm t).1) (pack.symm t).2
  map_add' u v := by
    funext t
    rw [show sourcePart (u+v) _ = sourcePart u (pack.symm t).1+
      sourcePart v (pack.symm t).1 from rfl,map_add]
    rfl
  map_smul' c u := by
    funext t
    rw [show sourcePart (c • u) _ = c • sourcePart u (pack.symm t).1 from rfl,map_smul]
    rfl

theorem output_sym (h : SymmetricOp M) : SymmetricOp (onOutput M X) := by
  intro u v
  have e (f g : LocalLabels d X → ℂ) :
      dot f g = ∑ w, dot (sourcePart f w) (sourcePart g w) := by
    rw [dot,← Equiv.sum_comp pack,Fintype.sum_prod_type]
    rfl
  rw [e,e]
  exact sum_congr rfl fun w _ => h (sourcePart u w) (sourcePart v w)

omit [Fintype X] [NeZero d] in
theorem part_test (i : Bool) (P : Operator (ZMod d)) (u : Space d X → ℂ)
    (a b : Bool) (x y : ZMod d) (z : X × X) :
    sourcePart (localTests i P u) (a,b,y,z,x) =
      if Offset.ready i (a,b,false) then
        fun j => P (fun k => part u (arrange i k y) a b z j) x
      else 0 := by
  funext j
  simp only [sourcePart,pack,Equiv.coe_fn_mk,localTests,LinearMap.coe_mk,AddHom.coe_mk,Offset.ready]
  split_ifs <;> rfl

omit [Fintype X] in
theorem transmit (i : Bool) (P : Operator (ZMod d)) (u : Space d X → ℂ) :
    localTests i P (lift M X u) = onOutput M X (localTests i P u) := by
  funext t
  rcases t with ⟨⟨a,b,c⟩,y,⟨z,j⟩,x⟩
  change (if Offset.ready i (a,b,false) then
    P (fun k => M (part u (arrange i k y) a b z) (c,j)) x else 0) =
    M (sourcePart (localTests i P u) (a,b,y,z,x)) (c,j)
  rw [part_test]
  split
  · exact interchange P M (fun k => part u (arrange i k y) a b z) _ _
  rw [map_zero,Pi.zero_apply]

theorem separate_sources (h : SymmetricOp M) (i : Bool) (φ : Source d) :
    Commute (sourceTerm i φ) (lift M X) :=
  gram_commutes _ _ (onOutput M X) (lift_symmetric M h) (output_sym M h)
    (transmit M i (pin φ))

end ClockNetwork.Flag

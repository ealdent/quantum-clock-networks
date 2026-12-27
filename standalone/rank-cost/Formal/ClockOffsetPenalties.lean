import Formal.ClockOffsetQuadratic

/-!
Collect the common tests into one linear map, and the
private tests into two others. The corresponding squared
norms are precisely the three penalties used in the law.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X)
variable (i : Bool) (M : Operator (ZMod d)) (u : Space d X → ℂ)

abbrev CommonLabels (d : ℕ) (X : Type) := Choice d × Rule × Device d X
abbrev LocalLabels (d : ℕ) (X : Type) := Flags × ZMod d × Device d X × ZMod d

def tests : Map (Space d X) (CommonLabels d X) where
  toFun v t := residual A B t.1 (row v t.1) t.2.1 t.2.2
  map_add' v w := by
    funext t
    exact congrFun (added A B t.1 (row v t.1) (row w t.1) t.2.1) t.2.2
  map_smul' c v := by
    funext t
    exact congrFun (scaled A B t.1 (row v t.1) c t.2.1) t.2.2

def localTests : Map (Space d X) (LocalLabels d X) where
  toFun v t := if ready i t.1 then M (port v i t.1 t.2.1 t.2.2.1) t.2.2.2 else 0
  map_add' v w := by
    funext t
    simp only [show port (v+w) i t.1 t.2.1 t.2.2.1 =
      port v i t.1 t.2.1 t.2.2.1 + port w i t.1 t.2.1 t.2.2.1 from rfl,map_add,Pi.add_apply]
    split <;> simp
  map_smul' c v := by
    funext t
    simp only [show port (c • v) i t.1 t.2.1 t.2.2.1 =
      c • port v i t.1 t.2.1 t.2.2.1 from rfl,map_smul,Pi.smul_apply,
      smul_eq_mul,RingHom.id_apply]
    split <;> simp

theorem common_cost : weight (tests A B u) = cost A B u := by
  rw [weight,Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type];rfl

theorem private_cost : weight (localTests i M u) = localCost i M u := by
  rw [weight,Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  by_cases e : ready i l
  · rw [if_pos e,Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [localTests,LinearMap.coe_mk,AddHom.coe_mk,if_pos e,weight]
  simp [localTests,e]

end ClockNetwork.Offset

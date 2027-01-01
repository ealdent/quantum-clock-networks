import GravStationaryQuotient
import HalfVarianceRigidity

/-! # The actual local observable algebra on the gravitational stationary tests -/
noncomputable section
namespace ADM.Quantum.GravStationary.Local
open TorusSpace Wheeler HJ Weight Polynomial
open Stationary (Critical)
open HalfFock (P)
open HalfFock.Variance
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2400

variable (u : Interaction) (r : Critical u)

abbrev Operator (u : Interaction) := Module.End ℂ (Test u)

def multiply (a : Test u) : Operator u where
  toFun := OrderTest.times a
  map_add' p q := by
    apply OrderTest.ext
    intro z
    change a.val.val z * (p.val.val z + q.val.val z) = a.val.val z * p.val.val z + a.val.val z * q.val.val z
    rw [mul_add]
  map_smul' c p := by
    apply OrderTest.ext
    intro z
    change a.val.val z * (c * p.val.val z) = c * (a.val.val z * p.val.val z)
    ring

/-- Compositions include commutators as well as products whose individual
factors need not preserve the span of the constraint images. -/
inductive Built : Operator u → Prop where
  | one : Built 1
  | position (a : Test u) : Built (multiply u a)
  | normal (N : R) : Built (normalOp u N)
  | spatial (Z : Vec R) : Built (spatialOp u r Z)
  | add {A B} : Built A → Built B → Built (A+B)
  | scale (c : ℂ) {A} : Built A → Built (c • A)
  | comp {A B} : Built A → Built B → Built (A*B)

theorem theta_built : Built u r (theta u) := by
  have e : theta u = multiply u (OrderTest.label (gravity u)) := by
    apply LinearMap.ext
    intro p
    apply OrderTest.ext
    intro z
    rw [theta_val]
    change _ = (OrderTest.label (gravity u)).val.val z * p.val.val z
    rw [OrderTest.label_val]
  rw [e]
  exact .position _

/-- Integration by parts moves a spatial derivative to the incoming
coefficient. A normal disappears even with a coefficient to its left. -/
theorem rearrange {A : Operator u} (h : Built u r A) (w : ℝ) (b : P) :
    ∃ c : P, ∀ p : Test u, poly (b * surface u r w (A p)) =
      poly (c * surface u r w p) := by
  induction h generalizing b with
  | one => exact ⟨b,fun _ => rfl⟩
  | position a =>
    refine ⟨b * surface u r w a,fun p => ?_⟩
    change poly (b * surface u r w (OrderTest.times a p)) = _
    rw [surface_mul,mul_assoc]
  | normal N =>
    refine ⟨0,fun p => ?_⟩
    rw [normal_zero,mul_zero,zero_mul]
  | spatial Z =>
    refine ⟨(-1:ℂ) • HalfFock.D Z b,fun p => ?_⟩
    rw [spatial_at,smul_mul_assoc,map_smul,neg_one_smul ℂ]
    have e := poly_D Z (b * surface u r w p)
    rw [HalfFock.D_mul,map_add] at e
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e)
  | add _ _ ih ik =>
    obtain ⟨c,hc⟩ := ih b
    obtain ⟨d,hd⟩ := ik b
    exact ⟨c+d,fun p => by rw [LinearMap.add_apply,map_add,mul_add,map_add,
      hc,hd,add_mul,map_add]⟩
  | scale a _ ih =>
    obtain ⟨c,hc⟩ := ih b
    exact ⟨a • c,fun p => by rw [LinearMap.smul_apply,map_smul,mul_smul_comm,map_smul,
      hc,smul_mul_assoc,map_smul]⟩
  | comp _ _ ih ik =>
    obtain ⟨c,hc⟩ := ih b
    obtain ⟨d,hd⟩ := ik c
    exact ⟨d,fun p => (hc _).trans (hd p)⟩
#print axioms theta_built
#print axioms rearrange
end ADM.Quantum.GravStationary.Local

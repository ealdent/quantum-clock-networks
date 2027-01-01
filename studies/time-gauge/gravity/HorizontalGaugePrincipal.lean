import HorizontalGaugeLetters

/-! # The bounded tests are actual unrestricted ADM polynomials

Both the primitive and the generator tested against it are
multiplications by bounded local functions before smearing. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded
open Quantum Quantum.Forced TorusSpace Wheeler Quantum.HJ
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 2048


def drive (u : Interaction) (Λ : ℝ) (i : I) : Operator :=
  br (H u Λ 1) (mult (meter i))

def readout (z : Q) (i : I) (f : V → R) : Values := fun k =>
  region.calculus.value z (region.constant (f k.2) * label i k.1)

def response (z : Q) (i : I) (f : V → R) : Values := fun k =>
  TorusSpace.avg (f k.2 * region.velocity z (label i k.1) (push z i))

def Expr.action (i : I) (f : V → R) : Expr → Operator
 | .number d => (d:ℂ) • 1
 | .slot k => measured (label i k.1) (f k.2)
 | .plus p q => action i f p + action i f q
 | .times p q => action i f p * action i f q

variable (u : Interaction) (Λ : ℝ) (i : I) (f : V → R) (z : Q) (ψ : Wave)

theorem response_pair (k : Slot) :
    region.calculus.value z (γ 1 (meter i) (region.constant (f k.2) * label i k.1)) =
    response z i f k := by
  rw [gamma_symm]
  let a := region.constant (f k.2) * label i k.1
  change (ofLabel (γ 1 a (meter i))).val z = _
  rw [← pairAt_label,pairAt_eval,momentumAt_label,momentumAt_label]
  change pairing (region.mom z a) (push z i) = _
  rw [← region.euler]
  unfold a
  rw [Region.velocity_mul,Region.velocity_const,Region.read_const,zero_mul,zero_add]
  rfl

theorem principal (k : Slot) :
    br (drive u Λ i) (measured (label i k.1) (f k.2)) =
    (-2:ℂ) • mult (γ 1 (meter i) (region.constant (f k.2)*label i k.1)) := by
  have he : drive u Λ i = br (gravK 1) (mult (meter i)) := by
    rw [drive,H_base,br,br,add_mul,mul_add,mult_comm]
    abel
  rw [he,measured,gravK_double]

theorem Expr.measurement (P : Expr) :
    (P.action i f ψ).val z = (P.value (readout z i f):ℂ)*ψ.val z := by
  induction P generalizing ψ with
  | number d => rfl
  | slot k => exact mult_apply _ _ _
  | plus p q hp hq =>
    change (p.action i f ψ).val z + (q.action i f ψ).val z = _
    rw [hp,hq,value,Complex.ofReal_add,add_mul]
  | times p q hp hq =>
    change (p.action i f (q.action i f ψ)).val z = _
    rw [hp,hq,value,Complex.ofReal_mul,mul_assoc]

private theorem add_rule (A B C : Operator) : br A (B+C) = br A B + br A C := by
  rw [br,br,br,mul_add,add_mul]
  abel

private theorem prod_rule (A B C : Operator) : br A (B*C) = br A B * C + B * br A C := by
  apply LinearMap.ext
  intro y
  simp only [br_apply,Module.End.mul_apply,LinearMap.add_apply,map_sub]
  abel

theorem Expr.double (P : Expr) :
    (br (drive u Λ i) (P.action i f) ψ).val z =
      (-2:ℂ) * (P.rate (readout z i f) (response z i f):ℂ) * ψ.val z := by
  induction P generalizing ψ with
  | number d =>
    have hc : br (drive u Λ i) ((d:ℂ) • (1:Operator)) = 0 :=
      sub_eq_zero.mpr ((Commute.one_right (drive u Λ i)).smul_right (d:ℂ)).eq
    rw [action,hc,rate,Complex.ofReal_zero,mul_zero,zero_mul]
    rfl
  | slot k =>
    rw [action,principal]
    change (-2:ℂ) * (mult _ ψ).val z = _
    rw [mult_apply,response_pair,mul_assoc]
    rfl
  | plus p q hp hq =>
    rw [action,add_rule]
    change (br _ (p.action i f) ψ).val z + (br _ (q.action i f) ψ).val z = _
    rw [hp,hq,rate,Complex.ofReal_add]
    ring
  | times p q hp hq =>
    rw [action,prod_rule]
    change (br _ (p.action i f) (q.action i f ψ)).val z +
      (p.action i f (br _ (q.action i f) ψ)).val z = _
    rw [hp,measurement,measurement,hq,rate,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
    ring

#print axioms principal
#print axioms Expr.measurement
#print axioms Expr.double
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal

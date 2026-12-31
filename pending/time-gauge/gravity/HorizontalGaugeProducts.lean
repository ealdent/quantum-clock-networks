import HorizontalGaugeLabels
import HorizontalGaugeSyntax
import HJTilt

/-! # Exact operator probes on the existing unrestricted ADM test space

The lapse is one. Both the cosmological term and the interaction
are arbitrary. Each polynomial below gives a genuine endomorphism
of Wave, with a computed commutator before any Hilbert realization. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic

open Quantum Quantum.Forced TorusSpace Wheeler Quantum.HJ
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 2048

abbrev Operator := Module.End ℂ Wave

def driver (u : Interaction) (Λ : ℝ) (i : I) :=
  br (H u Λ 1) (mult (metric.q i i))

def measured (a : L) (f : R) := mult (region.constant f * a)

theorem br_measured (u : Interaction) (Λ : ℝ) (i : I) (a : L) (f : R)
    {b : ℝ} (h : ∀ z, (pairAt 1 (ofLabel (region.constant f * a))
      (ofLabel (metric.q i i))).val z = b) :
    br (driver u Λ i) (measured a f) = ((-2:ℂ)*b) • (1:Operator) := by
  have h0 : driver u Λ i = br (gravK 1) (mult (metric.q i i)) := by
    rw [driver,H_base,br,br,add_mul,mul_add,mult_comm]
    abel
  rw [h0,measured,gravK_double]
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  have e := h z
  rw [pairAt_label,ofLabel_eval, gamma_symm] at e
  change (-2:ℂ) * (mult (γ 1 (metric.q i i) (region.constant f * a)) p).val z =
    ((-2:ℂ)*b) * p.val z
  rw [mult_apply,e,mul_assoc]

variable (u : Interaction) (Λ : ℝ) (i : I) {f : V → R}

theorem br_shifted {a : R} (ha : TorusSpace.avg a = 1) :
    br (driver u Λ i) (measured (shifted i) a) = ((3:ℂ)/2) • (1:Operator) := by
  rw [br_measured _ _ _ _ _ (b:=-3/4) (fun z => by rw [gamma_shifted,ha,mul_one])]
  norm_num

theorem br_still (a : R) : Commute (driver u Λ i) (measured (still i) a) := by
  have h := br_measured u Λ i _ a (b:=0) (fun z => gamma_still z i a)
  exact sub_eq_zero.mp (show br _ _ = 0 by simpa using h)

def Formula.op (i : I) (f : V → R) (x : V) : Formula → Operator
 | .number c => (c:ℂ) • 1
 | .delta y => measured (shifted i) (f y) - measured (shifted i) (f x)
 | .base y => measured (still i) (f y)
 | .plus p q => op i f x p + op i f x q
 | .times p q => op i f x p * op i f x q

theorem Formula.commutes (hf : ∀ y, TorusSpace.avg (f y) = 1) (x : V) (p : Formula) :
    Commute (driver u Λ i) (p.op i f x) := by
  induction p with
  | number c => exact (Commute.one_right _).smul_right (c:ℂ)
  | delta y =>
    apply sub_eq_zero.mp
    change br _ _ = 0
    rw [op,show ∀ A B C : Operator, br A (B-C) = br A B - br A C from
      fun A B C => by
        apply LinearMap.ext
        intro y
        simp only [br_apply,LinearMap.sub_apply,map_sub]
        abel,
      br_shifted u Λ i (hf y),br_shifted u Λ i (hf x)]
    abel
  | base y => exact br_still u Λ i (f y)
  | plus p q hp hq => exact hp.add_right hq
  | times p q hp hq => exact hp.mul_right hq

def reads (z : Q) (f : V → R) (a : L) (y : V) :=
  region.calculus.value z (region.constant (f y) * a)

theorem Formula.applies (f : V → R) (x : V) (p : Formula) (z : Q) (v : Wave) :
    (p.op i f x v).val z =
      (p.eval x (reads z f (shifted i)) (reads z f (still i)) : ℂ) * v.val z := by
  induction p generalizing v with
  | number c => rfl
  | delta y =>
    change (mult _ v).val z - (mult _ v).val z = _
    rw [mult_apply,mult_apply,eval,Complex.ofReal_sub,sub_mul]
    rfl
  | base y => exact mult_apply _ _ _
  | plus p q hp hq =>
    change (op i f x p v).val z + (op i f x q v).val z = _
    rw [hp,hq,eval,Complex.ofReal_add,add_mul]
  | times p q hp hq =>
    change (op i f x p (op i f x q v)).val z = _
    rw [hp,hq,eval,Complex.ofReal_mul,mul_assoc]

def Formula.test (i : I) (f : V → R) (x : V) (p : Formula) : Operator :=
  (1 + (measured (shifted i) (f x))^2) * p.op i f x

theorem Formula.response (hf : ∀ y, TorusSpace.avg (f y) = 1) (x : V) (p : Formula) :
    br (driver u Λ i) (p.test i f x) =
      (3:ℂ) • (measured (shifted i) (f x) * p.op i f x) := by
  let U := measured (shifted i) (f x)
  let D := driver u Λ i
  have e : br D (1+U^2) = (3:ℂ) • U := by
    rw [show br D (1+U^2) = br D U * U + U * br D U by
      apply LinearMap.ext
      intro y
      simp only [br_apply,pow_two,LinearMap.add_apply,Module.End.mul_apply,Module.End.one_apply,map_add,map_sub]
      abel]
    rw [show br D U = (3/2:ℂ) • (1:Operator) from br_shifted u Λ i (hf x),
      smul_mul_assoc,mul_smul_comm,one_mul,mul_one,← add_smul,show (3/2:ℂ)+3/2=3 by norm_num]
  rw [test,show ∀ A B C : Operator, br A (B*C) = br A B * C + B * br A C from
      fun A B C => by
        apply LinearMap.ext
        intro y
        simp only [br_apply,Module.End.mul_apply,LinearMap.add_apply,map_sub]
        abel,
    show br (driver u Λ i) (op i f x p) = 0 from sub_eq_zero.mpr (p.commutes u Λ i hf x).eq,
    mul_zero,add_zero,e,smul_mul_assoc]

#print axioms br_shifted
#print axioms br_still
#print axioms Formula.commutes
#print axioms Formula.applies
#print axioms Formula.response
end Kinetic
end ADM.MovingGauge.Horizontal

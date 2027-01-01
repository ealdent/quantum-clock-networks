import OrderFamilyVacuumBase
import ChernPolynomialSection

/-! # Multiplication by the gravitational Chern–Simons polynomial representatives

The complex polynomial acts on arbitrary polynomial waves through the existing
configuration-space section of the Chern quotient. -/
noncomputable section
namespace ADM.Quantum.Response.Order.Family
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

local notation "CS" => ADM.Quantum.Chern.label

def thetaAction (P : Polynomial ℂ) : Op where
  toFun := Weight.waveMul (Chern.liftPolynomial P).val
  map_add' p q := by
    apply Subtype.ext
    funext z
    rw [Weight.waveMul_apply,w_add,w_add,Weight.waveMul_apply,Weight.waveMul_apply,mul_add]
  map_smul' c p := by
    apply Subtype.ext
    funext z
    rw [Weight.waveMul_apply,w_smul,RingHom.id_apply,w_smul,Weight.waveMul_apply,mul_left_comm]

theorem theta_at (P : Polynomial ℂ) (w : Wave) (z : Q) :
    (thetaAction P w).val z = P.eval (v₀ z CS : ℂ) * w.val z := by
  change (Weight.waveMul (Chern.liftPolynomial P).val w).val z = _
  rw [Weight.waveMul_apply,Chern.lift_eval]

theorem theta_seed (P : Polynomial ℂ) : thetaAction P seed = (Chern.liftPolynomial P).val :=
  Weight.waveMul_seed _

theorem theta_const (c : ℂ) : thetaAction (Polynomial.C c) = c • (1 : Op) := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  funext z
  rw [theta_at,Polynomial.eval_C,LinearMap.smul_apply,Module.End.one_apply,w_smul]

theorem theta_add (P Q : Polynomial ℂ) :
    thetaAction (P+Q) = thetaAction P + thetaAction Q := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  funext z
  rw [theta_at,Polynomial.eval_add,LinearMap.add_apply,w_add,theta_at,theta_at,add_mul]

theorem theta_step (P : Polynomial ℂ) :
    thetaAction (P * Polynomial.X) = mult CS * thetaAction P := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  funext z
  rw [theta_at,Polynomial.eval_mul,Polynomial.eval_X,Module.End.mul_apply,mult_apply,
    theta_at,mul_comm (Polynomial.eval _ _),mul_assoc]

theorem theta_induction {M : Op → Prop}
    (cst : ∀ c : ℂ, M (c • (1:Op))) (add : ∀ A B, M A → M B → M (A+B))
    (step : ∀ A, M A → M (mult CS * A)) (P : Polynomial ℂ) : M (thetaAction P) := by
  induction P using Polynomial.induction_on with
  | C c => rw [theta_const]; exact cst c
  | add _ _ ha hb => rw [theta_add]; exact add _ _ ha hb
  | monomial n c h => rw [pow_succ,← mul_assoc,theta_step]; exact step _ h

theorem theta_comm {A : Op} (h : A * mult CS = mult CS * A) (P : Polynomial ℂ) :
    A * thetaAction P = thetaAction P * A := by
  refine theta_induction (M := fun T => A*T = T*A) ?_ ?_ ?_ P
  · intro c
    rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  · intro T U ht hu
    rw [mul_add,add_mul,ht,hu]
  · intro T ht
    rw [← mul_assoc,h,mul_assoc,ht,← mul_assoc]

theorem theta_preserves {U : Submodule ℂ E} (h : Preserves U (mult CS)) (P : Polynomial ℂ) :
    Preserves U (thetaAction P) := by
  refine theta_induction (M := Preserves U) ?_ ?_ ?_ P
  · intro c p hp
    rw [act_scale,show act (1 : Op) p = p from rfl]
    exact U.smul_mem _ hp
  · intro A T ha ht p hp
    rw [act_add]
    exact U.add_mem (ha hp) (ht hp)
  · intro A ha p hp
    exact h (ha hp)

#print axioms theta_at
#print axioms theta_induction
#print axioms theta_comm
#print axioms theta_preserves

end ADM.Quantum.Response.Order.Family

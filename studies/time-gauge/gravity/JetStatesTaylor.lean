import JetStatesFrame
import HalfFockDerivative

/-!
# Finite Taylor substitution

The input is a representation by commuting linear operators. The
coefficients are defined by genuine directional derivatives on the
polynomial space. No choice of representatives in a free algebra is made.
-/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open HalfFock
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1030000

structure Model (V : Type*) [AddCommGroup V] [Module ℂ V] where
  A : R → Module.End ℂ V
  unit : V
  add : ∀ f g x, A (f+g) x = A f x + A g x
  scale : ∀ (c : ℝ) f x, A (c • f) x = (c:ℂ) • A f x
  commute : ∀ f g x, A f (A g x) = A g (A f x)

namespace Model
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (M : Model V)

theorem zero (x : V) : M.A 0 x = 0 := by
  simpa using M.scale 0 0 x

def first : P →ₗ[ℂ] V where
  toFun p := p.val 0 • M.unit
  map_add' p q := add_smul (p.val 0) (q.val 0) _
  map_smul' r p := mul_smul r (p.val 0) _

def step (F : P →ₗ[ℂ] V) : List R → P →ₗ[ℂ] V
  | [] => 0
  | e::es => (M.A e).comp (F.comp (d e)) + step F es

theorem step_zero (es : List R) (p : P) : M.step 0 es p = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [step,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearMap.zero_apply,map_zero,ih,zero_add]

theorem step_lit (es : List R) (F : P →ₗ[ℂ] V) (z : ℂ) : M.step F es (lit z) = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [step,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      d_lit,map_zero,map_zero,ih,zero_add]

theorem step_field (es : List R) (F G : P →ₗ[ℂ] V) (f : R)
    (h : ∀ p, F (field f*p) = M.A f (G p)) (p : P) :
    M.step F es (field f*p) = M.A (replay es f) (F p) + M.A f (M.step G es p) := by
  induction es with
  | nil => rw [replay,M.zero,step,step,LinearMap.zero_apply,LinearMap.zero_apply,map_zero,zero_add]
  | cons e es ih =>
    rw [step,step,LinearMap.add_apply,LinearMap.add_apply,LinearMap.comp_apply,
      LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,d_step,map_add,
      map_smul,h,map_add,map_smul,ih,replay,M.add,M.scale,map_add,M.commute e f,B]
    abel

def coeff (es : List R) : ℕ → P →ₗ[ℂ] V
  | 0 => M.first
  | n+1 => ((n:ℂ)+1)⁻¹ • M.step (coeff es n) es

private theorem nz (n : ℕ) : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n

theorem step_coeff (es : List R) (n : ℕ) (p : P) :
    M.step (M.coeff es n) es p = ((n:ℂ)+1) • M.coeff es (n+1) p := by
  rw [coeff,LinearMap.smul_apply,smul_inv_smul₀ (nz n)]

theorem first_field (f : R) (p : P) : M.first (field f*p) = 0 := by
  change (B f 0 * p.val 0) • M.unit = 0
  rw [B_zero,zero_mul,zero_smul]

theorem coeff_field {es : List R} {f : R} (he : replay es f = f) (n : ℕ) (p : P) :
    M.coeff es (n+1) (field f*p) = M.A f (M.coeff es n p) := by
  induction n generalizing p with
  | zero =>
    simp only [coeff]
    rw [LinearMap.smul_apply,M.step_field es M.first 0 f
      (by intro q; rw [first_field,LinearMap.zero_apply,map_zero]),he,M.step_zero,map_zero,
      add_zero,Nat.cast_zero,zero_add,inv_one,one_smul]
  | succ n ih =>
    have ea (x : V) : x + ((n:ℂ)+1) • x = ((↑(n+1:ℕ):ℂ)+1) • x := by
      rw [Nat.cast_succ,add_smul ((n:ℂ)+1) 1 x,one_smul,add_comm]
    rw [coeff,LinearMap.smul_apply,M.step_field es _ _ f ih p,he,M.step_coeff,
      map_smul,ea,inv_smul_smul₀ (nz (n+1))]

def taylor (es : List R) : ℕ → P →ₗ[ℂ] V
  | 0 => M.first
  | n+1 => taylor es n + M.coeff es (n+1)

theorem taylor_lit (es : List R) (n : ℕ) (z : ℂ) : M.taylor es n (lit z) = z • M.unit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [taylor,LinearMap.add_apply,ih,coeff,LinearMap.smul_apply,M.step_lit,smul_zero,add_zero]

theorem taylor_field {es : List R} {f : R} (he : replay es f = f) (n : ℕ) (p : P) :
    M.taylor es (n+1) (field f*p) = M.A f (M.taylor es n p) := by
  induction n with
  | zero =>
    simp only [taylor]
    rw [LinearMap.add_apply,M.first_field,M.coeff_field he,coeff,zero_add]
  | succ n ih =>
    rw [taylor,LinearMap.add_apply,ih,M.coeff_field he,taylor,
      LinearMap.add_apply,map_add]

#print axioms step_field
#print axioms coeff_field
#print axioms taylor_field
end Model
end ADM.Quantum.JetStates

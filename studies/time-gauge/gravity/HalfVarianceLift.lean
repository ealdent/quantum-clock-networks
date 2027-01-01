import HalfVariancePolynomial

/-! # A directional inverse Euler operator represents the variance

For a normalized direction f, E p = d_f (X_f p). The identity
m_a(X_f² p) = a² m_a(E p) turns an algebraic inverse into a
polynomial representative of multiplication by the variance.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Variance
open TorusSpace Polynomial
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 230000

def euler (f : R) (n : ℕ) : Module.End ℂ P :=
  ((n:ℂ)+1) • LinearMap.id + (LinearMap.mul ℂ P (field f)).comp (d f)

theorem euler_apply (f : R) (n : ℕ) (p : P) :
    euler f n p = ((n:ℂ)+1) • p + field f * d f p := rfl

theorem euler_step (f g : R) (n : ℕ) (p : P) :
    euler f n (field g*p) = field g*euler f n p + B g f • (field f*p) := by
  rw [euler_apply,euler_apply,d_step,mul_add,mul_add,mul_smul_comm,mul_smul_comm,
    mul_left_comm (field f) (field g)]
  abel

variable {f : R} (hf : B f f = 1)

theorem euler_succ (hf : B f f = 1) (n : ℕ) (p : P) :
    euler f n (field f*p) = field f * euler f (n+1) p := by
  rw [euler_step,hf,one_smul,euler_apply,euler_apply,Nat.cast_add,Nat.cast_one,
    add_smul ((n:ℂ)+1),one_smul,mul_add,mul_add,mul_add]
  abel

theorem euler_surj (hf : B f f = 1) (n : ℕ) : Function.Surjective (euler f n) := by
  intro p
  induction p using polys_induction generalizing n with
  | constant z =>
    refine ⟨((n:ℂ)+1)⁻¹ • lit z,?_⟩
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [map_smul,euler_apply,d_lit,mul_zero,add_zero,inv_smul_smul₀ hn]
  | add p q ih ik =>
    obtain ⟨r,hr⟩ := ih n
    obtain ⟨s,hs⟩ := ik n
    exact ⟨r+s,by rw [map_add,hr,hs]⟩
  | step g p ih =>
    obtain ⟨r,hr⟩ := ih n
    obtain ⟨s,hs⟩ := ih (n+1)
    refine ⟨field g*r - B g f • (field f*r) + B g f • (field f*s),?_⟩
    rw [map_add,map_sub,map_smul,map_smul,euler_step,euler_step,euler_succ hf,
      hr,hs,hf,one_smul,smul_add]
    abel

theorem euler_zero (hf : B f f = 1) (p : P) :
    euler f 0 p = d f (field f*p) := by
  rw [euler_apply,Nat.cast_zero,zero_add,d_step,hf]

theorem euler_inj (hf : B f f = 1) : Function.Injective (euler f 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  rw [euler_zero hf] at hp
  apply HalfFock.ext
  intro h
  change p.val h = 0
  by_cases hh : B f h = 0
  · rw [d_step,hf,one_smul] at hp
    have e := congrArg (fun q : P => q.val h) hp
    change p.val h + B f h * (d f p).val h = 0 at e
    rwa [hh,zero_mul,add_zero] at e
  let t := -avg (f*h)
  have hd (r : ℝ) : HasDerivAt (fun s : ℝ => (field f*p).val (h+s • f)) 0 r := by
    simpa only [hp] using HalfFock.deriv f h (field f*p) r
  have e := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) 0 t
  have ht : B f (h+t • f) = 0 := by
    rw [B_add,B_smul,hf,mul_one,show (t:ℂ) = -B f h from Complex.ofReal_neg _,add_neg_cancel]
  rw [zero_smul,add_zero] at e
  change B f h * p.val h = B f (h+t • f) * p.val (h+t • f) at e
  rw [ht,zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left hh

def primitive (hf : B f f = 1) : P ≃ₗ[ℂ] P :=
  (LinearEquiv.ofBijective (euler f 0) ⟨euler_inj hf,euler_surj hf 0⟩).symm

theorem primitive_spec (hf : B f f = 1) (p : P) : euler f 0 (primitive hf p) = p :=
  (primitive hf).symm_apply_apply _

def directional (hf : B f f = 1) : Module.End ℂ P :=
  (LinearMap.mul ℂ P (field f ^ 2)).comp (primitive hf).toLinearMap

theorem directional_apply (hf : B f f = 1) (p : P) :
    directional hf p = field f ^ 2 * primitive hf p := rfl

theorem directional_one (hf : B f f = 1) : directional hf 1 = field f ^ 2 := by
  have h : primitive hf 1 = 1 := by
    apply euler_inj hf
    rw [primitive_spec,euler_zero hf,mul_one,d_field,hf,lit_one]
  rw [directional_apply,h,mul_one]

theorem poly_directional (hf : B f f = 1) (p : P) :
    poly (directional hf p) = X * poly p := by
  rw [directional_apply,sq,mul_assoc,poly_step,← euler_zero hf,primitive_spec]

def liftVar : Module.End ℂ P := directional unit_B

theorem liftVar_one : liftVar 1 = field 1 ^ 2 := directional_one unit_B
theorem poly_liftVar (p : P) : poly (liftVar p) = X * poly p := poly_directional unit_B p

theorem moment_liftVar (a : ℝ) (p : P) :
    moment a (liftVar p) = (a:ℂ)^2 * moment a p := by
  rw [← poly_eval,poly_liftVar,eval_mul,eval_X,poly_eval]

theorem poly_surjective : Function.Surjective poly := by
  intro r
  induction r using Polynomial.induction_on with
  | C z => exact ⟨lit z,poly_lit z⟩
  | add p q ih ik =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := ik
    exact ⟨u+v,by rw [map_add,hu,hv]⟩
  | monomial n c ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨liftVar p,by rw [poly_liftVar,hp,pow_succ,mul_comm X,mul_assoc]⟩

#print axioms euler_surj
#print axioms euler_inj
#print axioms directional_one
#print axioms poly_directional
#print axioms moment_liftVar
#print axioms poly_surjective
end ADM.Quantum.HalfFock.Variance

import HalfFock

/-!
# Even Hermite polynomials in one Gaussian direction

For X = field f, assume B(f,f)=1 and d_f p=0. The normalized even
Hermite polynomials times p all agree with p modulo X. Their pairwise
orthogonality and exact norm recurrence follow from Stein's identity.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Axis
open TorusSpace
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 840000

theorem d_adj (f : R) (p : P) : d f (adj p) = adj (d f p) := by
  induction p using polys_induction with
  | constant z => rw [adj_lit,d_lit,d_lit,map_zero]
  | add p q ih ik => rw [map_add,map_add,ih,ik,map_add,map_add]
  | step g p ih =>
    rw [adj_mul,adj_field,d_step,ih,d_step,map_add,map_smulₛₗ,adj_mul,adj_field]
    rw [show conj (B g f) = B g f from Complex.conj_ofReal _]

def rise (f : R) : Module.End ℂ P where
  toFun p := field f * p - d f p
  map_add' p q := by rw [mul_add,map_add]; abel
  map_smul' c p := by rw [mul_smul_comm,map_smul,smul_sub]; rfl

theorem rise_apply (f : R) (p : P) : rise f p = field f * p - d f p := rfl

theorem rise_form (f : R) (p q : P) : form (rise f p) q = form p (d f q) := by
  rw [rise_apply,form_apply,map_sub,adj_mul,adj_field,sub_mul,mul_assoc,map_sub,stein,
    d_mul,d_adj,map_add,form_apply,add_sub_cancel_left]

theorem rise_swap (f : R) (p q : P) : form p (rise f q) = form (d f p) q := by
  rw [← form_conj,rise_form,form_conj]

theorem deriv_rise {f : R} (hf : B f f = 1) (p : P) :
    d f (rise f p) = p + rise f (d f p) := by
  rw [rise_apply,map_sub,d_step,hf,one_smul,rise_apply,add_sub_assoc]

def odd (n : ℕ) : ℂ := 2*n+1

theorem odd_ne (n : ℕ) : odd n ≠ 0 := by
  have h : (0:ℝ) < 2*n+1 := by positivity
  simpa only [odd,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_natCast] using Complex.ofReal_ne_zero.mpr h.ne'

theorem odd_conj (n : ℕ) : conj (odd n) = odd n := by
  rw [odd,← one_add_one_eq_two,map_add,map_mul,map_add,map_one,map_natCast]

def even (f : R) (p : P) : ℕ → P
  | 0 => p
  | n+1 => -(odd n)⁻¹ • rise f (rise f (even f p n))

variable {f : R} {p : P} (hf : B f f = 1) (hp : d f p = 0)
include hf hp

theorem eigen (n : ℕ) : d f (rise f (even f p n)) = odd n • even f p n := by
  induction n with
  | zero => rw [even,deriv_rise hf,hp,map_zero,add_zero,show odd 0 = 1 by norm_num [odd],one_smul]
  | succ n ih =>
    rw [deriv_rise hf,even,map_smul,deriv_rise hf,ih,map_smul,map_smul,map_add,map_smul]
    rw [show odd (n+1) = 2 + odd n by simp [odd]; ring]
    module

theorem lower_twice (n : ℕ) :
    d f (d f (even f p (n+1))) = -(odd n + 1) • even f p n := by
  rw [even,map_smul,deriv_rise hf,eigen hf hp n,map_smul,map_smul,map_add,
    map_smul,eigen hf hp n]
  rw [smul_smul (odd n),← add_smul,smul_smul]
  congr 1
  field_simp [odd_ne n]
  ring

theorem difference (n : ℕ) :
    even f p (n+1) = even f p n + field f * (-(odd n)⁻¹ • rise f (even f p n)) := by
  rw [even,rise_apply f (rise f _),eigen hf hp n,smul_sub,smul_smul,
    neg_mul,inv_mul_cancel₀ (odd_ne n),neg_one_smul,mul_smul_comm]
  abel

theorem orthogonal {n m : ℕ} (hne : n ≠ m) : form (even f p n) (even f p m) = 0 := by
  have h : form (d f (rise f (even f p n))) (even f p m) =
      form (even f p n) (d f (rise f (even f p m))) := by
    rw [← rise_form,← rise_swap]
  rw [eigen hf hp n,eigen hf hp m,map_smulₛₗ,LinearMap.smul_apply,map_smul,odd_conj,
    smul_eq_mul,smul_eq_mul] at h
  have ne : odd n ≠ odd m := by
    intro e
    apply hne
    apply Nat.cast_injective (R := ℂ)
    exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (add_right_cancel e)
  exact (mul_eq_mul_right_iff.mp h).resolve_left ne

theorem moment_step (n : ℕ) :
    odd n * form (even f p (n+1)) (even f p (n+1)) =
      (odd n + 1) * form (even f p n) (even f p n) := by
  have e : rise f (rise f (even f p n)) = -odd n • even f p (n+1) := by
    rw [even,smul_smul,neg_mul_neg,mul_inv_cancel₀ (odd_ne n),one_smul]
  have h := rise_form f (rise f (even f p n)) (even f p (n+1))
  rw [e,rise_form,lower_twice hf hp n,map_smulₛₗ,LinearMap.smul_apply,map_neg,odd_conj,
    map_smul,smul_eq_mul,smul_eq_mul,neg_mul,neg_mul] at h
  exact neg_injective h

theorem norm_step (n : ℕ) :
    (2*(n:ℝ)+1) * ‖embed (even f p (n+1))‖^2 =
      (2*(n:ℝ)+2) * ‖embed (even f p n)‖^2 := by
  have h := congrArg Complex.re (moment_step hf hp n)
  rw [← embed_inner,← embed_inner] at h
  have r (q : P) : (⟪embed q,embed q⟫_ℂ).re = ‖embed q‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp [odd,Complex.mul_re,r] at h
  linarith only [h]

#print axioms rise_form
#print axioms eigen
#print axioms lower_twice
#print axioms difference
#print axioms orthogonal
#print axioms norm_step
end ADM.Quantum.HalfFock.Axis

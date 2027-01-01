import HalfUnitaryCameron

/-! # The infinitesimal Cameron–Martin translation on polynomials -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped InnerProductSpace
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000

private def raw (f : R) (p q : P) (s : ℝ) :=
  wave f (s*(1/2:ℂ)) (q * translate (-(s • f)) p)

private theorem raw_zero (f : R) (p q : P) : raw f p q 0 = embed (q*p) := by
  rw [raw,Complex.ofReal_zero,zero_mul,wave_zero,zero_smul,neg_zero,translate_zero]

private theorem raw_step (f g : R) (p q : P) (s : ℝ) :
    raw f (field g*p) q s = raw f p (q*field g) s +
      (-(s:ℂ)*B g f) • raw f p q s := by
  unfold raw
  rw [translate_mul,translate_field,B_neg,B_smul,neg_mul,add_mul,lit_mul,mul_add,
    mul_smul_comm,← mul_assoc,map_add,map_smul]

private theorem raw_deriv (f : R) (p q : P) :
    HasDerivAt (raw f p q)
      ((1/2 : ℂ) • embed (field f * (q*p)) - embed (q*d f p)) 0 := by
  induction p using polys_induction generalizing q with
  | constant c =>
    rw [d_lit,mul_zero,map_zero,sub_zero]
    have h := wave_deriv f (1/2) (q*lit c) 0
    rw [Complex.ofReal_zero,zero_mul,wave_zero] at h
    exact h
  | add p r ih ik =>
    convert (ih q).fun_add (ik q) using 1
    · funext s
      simp only [raw,map_add,mul_add]
    · simp only [map_add,mul_add,smul_add]
      abel
  | step g p ih =>
    have k := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.neg.mul_const (B g f)).fun_smul (ih q)
    have h := (ih (q*field g)).fun_add k
    simp only [Pi.neg_apply,Complex.ofReal_zero,Complex.ofReal_one,neg_zero,zero_mul,zero_smul,zero_add,
      neg_one_mul,neg_smul,raw_zero] at h
    convert h using 1
    · funext s
      rw [raw_step]
    · rw [d_step,mul_add,mul_smul_comm,map_add,map_smul]
      simp only [mul_assoc]
      abel

private theorem amplitude_deriv (f : R) :
    HasDerivAt (fun s : ℝ => amplitude (s • f)) 0 0 := by
  have h := (((((hasDerivAt_id' (0:ℝ)).ofReal_comp.fun_pow 2).mul_const
    (B f f)).neg).div_const 4).cexp
  simp only [Nat.reduceSub,pow_one,Complex.ofReal_zero,mul_zero,zero_mul,neg_zero,
    zero_div] at h
  convert h using 1
  funext s
  rw [amplitude,B_smul,B_symm (s • f) f,B_smul,Pi.neg_apply]
  ring_nf

def drift (f : R) (p : P) := (1/2:ℂ) • embed (field f*p) - embed (d f p)

theorem T_generator (f : R) (p : P) :
    HasDerivAt (fun s : ℝ => T (s • f) (embed p)) (drift f p) 0 := by
  have h := (amplitude_deriv f).fun_smul (raw_deriv f p 1)
  simp only [zero_smul,amplitude_zero,one_smul,add_zero,one_mul] at h
  convert h using 1
  funext s
  rw [T_embed,wave_smul,raw,one_mul]

theorem T_deriv (f : R) (p : P) (t : ℝ) :
    HasDerivAt (fun s : ℝ => T (s • f) (embed p)) (T (t • f) (drift f p)) t := by
  have k := (hasDerivAt_id' t).sub_const t
  have h := (T_generator f p).scomp_of_eq t k (sub_self t).symm
  rw [one_smul] at h
  have u := ((T (t • f)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  apply u.congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun s => ?_
  change T (s • f) (embed p) = T (t • f) (T ((s-t) • f) (embed p))
  rw [T_add,← add_smul,add_sub_cancel]

#print axioms T_generator
#print axioms T_deriv
end ADM.Quantum.HalfFock

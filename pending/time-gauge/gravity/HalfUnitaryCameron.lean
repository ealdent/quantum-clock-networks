import HalfUnitaryTranslate

/-! # The Cameron–Martin unitary group
T(f) transports p(h) to exp(B_f(h)/2 − B_f(f)/4) p(h−f).
The formula is interpreted by norm-convergent polynomial series.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 240000

theorem transport_kernel (f g : R) :
    (amplitude f * amplitude g) •
      ((kernel f (1/2) g (1/2)).comp (translate (-f))) =
    amplitude (g-f) • single (g-f) (1/2) := by
  refine (((kernel_tilt _ _ _ _).translate_by (-f)).scale _).unique
    ((single_tilt _ _).scale _) ?_ ?_
  · intro a
    rw [B_sub_left,B_neg,B_symm a f]
    simp only [map_div₀,map_one,map_ofNat]
    ring
  · simp only [LinearMap.smul_apply,LinearMap.comp_apply,translate_one,smul_eq_mul,
      kernel_vacuum,single_vacuum,amplitude,← Complex.exp_add]
    congr 1
    rw [exponent,B_sub_left,B_sub,B_sub,B_symm g f]
    simp only [map_div₀,map_one,map_ofNat]
    ring

def displaced (f : R) : P →ₗ[ℂ] Space :=
  amplitude f • ((wave f (1/2)).comp (translate (-f)))

theorem displaced_apply (f : R) (p : P) :
    displaced f p = amplitude f • wave f (1/2) (translate (-f) p) := rfl

theorem displaced_start (p : P) : displaced 0 p = embed p := by
  rw [displaced_apply,amplitude_zero,one_smul,neg_zero,translate_zero,wave_origin]

theorem displaced_cross (f g : R) (p q : P) :
    ⟪displaced f p,displaced g q⟫_ℂ = ⟪embed p,displaced (g-f) q⟫_ℂ := by
  rw [displaced_apply,displaced_apply,displaced_apply,inner_smul_left,inner_smul_right,
    inner_smul_right,amplitude_real,wave_inner,embed_wave,← mul_assoc]
  have e := LinearMap.congr_fun (transport_kernel f g) (adj p * translate (-(g-f)) q)
  rw [LinearMap.smul_apply,LinearMap.comp_apply,translate_mul,translate_adj,translate_add,
    show -f + -(g-f) = -g by abel,LinearMap.smul_apply] at e
  exact e

def translationOrbit : Orbit where
  act := displaced
  start := displaced_start
  cross := displaced_cross

def T : R → Unitary := translationOrbit.unitary

theorem T_embed (f : R) (p : P) :
    T f (embed p) = amplitude f • wave f (1/2) (translate (-f) p) :=
  translationOrbit.unitary_embed f p

theorem T_zero (x : Space) : T 0 x = x := translationOrbit.zero _

theorem T_add (f g : R) (x : Space) : T f (T g x) = T (f+g) x := translationOrbit.add _ _ _

theorem T_move (f : R) (x y : Space) : ⟪T f x,y⟫_ℂ = ⟪x,T (-f) y⟫_ℂ :=
  translationOrbit.move _ _ _

theorem translated_vacuum (f : R) :
    ⟪embed 1,T f (embed 1)⟫_ℂ = (Real.exp (-variance f/8):ℂ) := by
  rw [T_embed,translate_one,inner_smul_right,← single_apply,single_vacuum,
    amplitude,← Complex.exp_add,Complex.ofReal_exp,B_self]
  congr 1
  push_cast
  ring

#print axioms T_embed
#print axioms T_add
#print axioms translated_vacuum
end ADM.Quantum.HalfFock

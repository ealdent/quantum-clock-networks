import HalfUnitaryGaussian
import HalfUnitaryOrbit

/-! # The unitary group of real lapse profiles
Our sign convention is U(f) = exp(−i M_f).
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 230000

theorem B_sub_left (g f a : R) : B (g-f) a = B g a - B f a := by
  rw [B_symm,B_sub,B_symm a g,B_symm a f]

theorem B_neg (g a : R) : B g (-a) = -B g a := by
  rw [← zero_sub a,B_sub,B_zero,zero_sub]

theorem wave_origin (z : ℂ) (p : P) : wave 0 z p = embed p := by
  simpa only [zero_smul,Complex.ofReal_zero,zero_mul,wave_zero] using
    wave_smul (0:R) z p 0

theorem imaginary_kernel (f g : R) :
    kernel f (-Complex.I) g (-Complex.I) = single (g-f) (-Complex.I) := by
  apply (kernel_tilt _ _ _ _).unique (single_tilt _ _)
  · intro a
    rw [B_sub_left,map_neg,Complex.conj_I]
    ring
  · rw [kernel_vacuum,single_vacuum]
    congr 1
    rw [exponent,B_sub_left,B_sub,B_sub,B_symm g f,map_neg,Complex.conj_I]
    ring

def phaseOrbit : Orbit where
  act f := wave f (-Complex.I)
  start := wave_origin _
  cross f g p q := by rw [wave_inner,embed_wave,imaginary_kernel]

def U : R → Unitary := phaseOrbit.unitary

theorem U_embed (f : R) (p : P) : U f (embed p) = wave f (-Complex.I) p :=
  phaseOrbit.unitary_embed f p

theorem U_zero (x : Space) : U 0 x = x := phaseOrbit.zero _

theorem U_add (f g : R) (x : Space) : U f (U g x) = U (f+g) x := phaseOrbit.add _ _ _

theorem U_move (f : R) (x y : Space) : ⟪U f x,y⟫_ℂ = ⟪x,U (-f) y⟫_ℂ :=
  phaseOrbit.move _ _ _

theorem U_series (f : R) (t : ℝ) (p : P) :
    HasSum (term f ((t:ℂ)*(-Complex.I)) p) (U (t • f) (embed p)) := by
  rw [U_embed,wave_smul]
  exact wave_sum _ _ _

theorem U_deriv (f : R) (p : P) (t : ℝ) :
    HasDerivAt (fun s : ℝ => U (s • f) (embed p))
      ((-Complex.I) • U (t • f) (embed (field f * p))) t := by
  simp_rw [U_embed,wave_smul]
  exact wave_deriv f _ p t

theorem U_generator (f : R) (p : P) :
    HasDerivAt (fun s : ℝ => U (s • f) (embed p))
      ((-Complex.I) • embed (field f * p)) 0 := by
  simpa only [zero_smul,U_zero] using U_deriv f p 0

theorem characteristic (f : R) :
    ⟪embed 1,U f (embed 1)⟫_ℂ = (Real.exp (-(avg (f^2))/2):ℂ) := by
  rw [U_embed,← single_apply,single_vacuum,Complex.ofReal_exp]
  congr 1
  rw [neg_sq,Complex.I_sq,B_self,variance,pow_two]
  push_cast
  ring

#print axioms U_add
#print axioms U_deriv
#print axioms U_generator
#print axioms characteristic
end ADM.Quantum.HalfFock

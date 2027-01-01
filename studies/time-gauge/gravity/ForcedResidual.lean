import ForcedOrder
import Mathlib.Algebra.QuadraticDiscriminant

/-! # A two-test residual inequality, allowing an arbitrary complex energy -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ Weight
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1200000

variable {W : Submodule ℂ Wave} {ℓ : Wave →ₗ[ℂ] ℂ} {p : Wave}
  {u : Interaction} {Λ : ℝ} {N : R} {c : ℂ}

def potentialError (u : Interaction) (Λ : ℝ) (N : R) (c : ℂ) :=
  defect u Λ N c (adjointTest u Λ N c)

theorem defect_value (u : Interaction) (Λ : ℝ) (N : R) (c : ℂ) (p : Wave) (z : Q) :
    (defect u Λ N c p).val z = (gravK N p).val z +
      ((region.calculus.value z (normal u Λ N).U : ℂ) - c) * p.val z := by
  rw [defect,H_base,LinearMap.add_apply,Submodule.coe_sub,Pi.sub_apply,
    Submodule.coe_add,Pi.add_apply,mult_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,sub_mul,add_sub_assoc]

theorem potential_error (u : Interaction) (Λ : ℝ) (N : R) (c : ℂ) (z : Q) :
    (potentialError u Λ N c).val z =
      (((region.calculus.value z (normal u Λ N).U - c.re)^2 + c.im^2 : ℝ) : ℂ) := by
  rw [potentialError,defect_value,adjointTest,map_sub,map_smul,gravK_atom,gravK_seed,
    smul_zero,sub_zero,Submodule.coe_zero,Pi.zero_apply,zero_add,Submodule.coe_sub,Pi.sub_apply,
    atom_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,seed_apply,mul_one]
  apply Complex.ext <;>
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im] <;> ring

theorem error_pos (u : Interaction) (Λ : ℝ) (N : R) (c : ℂ) :
    PositiveWave (potentialError u Λ N c) :=
  fun z => ⟨_,add_nonneg (sq_nonneg _) (sq_nonneg _),potential_error u Λ N c z⟩

def pencil (u : Interaction) (Λ : ℝ) (N : R) (c : ℂ) (p : Wave) (t : ℝ) : Wave :=
  ((t*t:ℝ):ℂ) • potentialError u Λ N c +
    ((2*t:ℝ):ℂ) • (defect u Λ N c p - gravK N p + (Complex.I * c.im) • p) +
    waveMul p p

theorem pencil_pos (u : Interaction) (Λ : ℝ) (N : R) (c : ℂ) (hr : RealWave p) (t : ℝ) :
    PositiveWave (pencil u Λ N c p t) := by
  intro z
  obtain ⟨r,e⟩ := hr z
  let a := region.calculus.value z (normal u Λ N).U
  refine ⟨(r+t*(a-c.re))^2+(t*c.im)^2,add_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  simp only [pencil,Submodule.coe_add,Submodule.coe_sub,Pi.add_apply,Pi.sub_apply,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,potential_error,
    waveMul_apply,defect_value,e,a]
  have d : c = c.re + Complex.I * c.im := by
    rw [mul_comm]
    exact (Complex.re_add_im c).symm
  nth_rw 1 [show (region.calculus.value z (normal u Λ N).U : ℂ) - c =
    (region.calculus.value z (normal u Λ N).U : ℂ) - (c.re + Complex.I * c.im)
      from congrArg (fun x => (region.calculus.value z (normal u Λ N).U : ℂ) - x) d]
  push_cast
  ring

theorem Closed.pencil_mem (h : Closed W u Λ N) (c : ℂ) (hp : p ∈ W) (t : ℝ) :
    pencil u Λ N c p t ∈ W :=
  W.add_mem (W.add_mem (W.smul_mem _ (h.defect_mem c (h.adjoint_mem c)))
    (W.smul_mem _ (W.add_mem (W.sub_mem (h.defect_mem c hp) (h.kinetic hp))
      (W.smul_mem _ hp)))) (h.product hp hp)

theorem Ordered.residual (o : Ordered W ℓ) (h : Closed W u Λ N) (c : ℂ)
    (hp : p ∈ W) (hr : RealWave p) :
    ((ℓ (defect u Λ N c p)).re - (ℓ (gravK N p)).re)^2 ≤
      (ℓ (potentialError u Λ N c)).re * (ℓ (waveMul p p)).re := by
  have q : ∀ t : ℝ, 0 ≤ (ℓ (potentialError u Λ N c)).re * (t*t) +
      (2*((ℓ (defect u Λ N c p)).re - (ℓ (gravK N p)).re))*t +
      (ℓ (waveMul p p)).re := by
    intro t
    have e := nonneg_re (o (h.pencil_mem c hp t) (pencil_pos u Λ N c hr t))
    simp only [pencil,map_add,map_sub,map_smul,smul_eq_mul,Complex.add_re,
      Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,o.real h hp hr,zero_mul,mul_zero,sub_zero,add_zero] at e
    linarith
  have e := discrim_le_zero q
  rw [discrim] at e
  linarith

theorem EigenTest.kinetic_zero (s : EigenTest W ℓ u Λ N c) (o : Ordered W ℓ)
    (h : Closed W u Λ N) (hp : p ∈ W) (hr : RealWave p) : (ℓ (gravK N p)).re = 0 := by
  have e := o.residual h c hp hr
  rw [potentialError,s.vanish (h.adjoint_mem _),s.vanish hp,Complex.zero_re,
    zero_mul,zero_sub,neg_sq] at e
  exact sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _))

#print axioms defect_value
#print axioms potential_error
#print axioms pencil_pos
#print axioms Ordered.residual
#print axioms EigenTest.kinetic_zero
end ADM.Quantum.Forced

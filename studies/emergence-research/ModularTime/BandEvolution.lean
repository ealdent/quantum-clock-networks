import ModularTime.BandSines

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology

open scoped InnerProductSpace ComplexConjugate
open SpectrumTest CompactlySupported CompactlySupportedContinuousMap

namespace Band
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]


variable {H : E →L[ℂ] E}

namespace Eval

variable (F : Eval H)

def orbit (v : E) (t : ℝ) := F.run v (cosine t) + Complex.I • F.run v (sine t)

theorem zero (v : E) : F.orbit v 0 = v := by
  rw [orbit,cosine_zero,sine_zero,map_zero,smul_zero,add_zero]
  change F.val 1 v = v
  rw [map_one,ContinuousLinearMap.one_apply]

theorem motion (v : E) (t : ℝ) :
    HasDerivAt (F.orbit v) (Complex.I • H (F.orbit v t)) t := by
  have a := (F.run v).hasFDerivAt.comp_hasDerivAt t (cosine_deriv t)
  have b := (F.run v).hasFDerivAt.comp_hasDerivAt t (sine_deriv t)
  have w := a.add (b.const_smul Complex.I)
  rw [map_neg,F.run_mul,F.run_mul] at w
  rw [orbit,map_add,map_smul,smul_add,smul_smul,Complex.I_mul_I,neg_smul,one_smul,add_comm]
  exact w

omit [CompleteSpace E] in
theorem uniqueness (s : ∀ u v, ⟪H u,v⟫_ℂ = ⟪u,H v⟫_ℂ)
    {f : ℝ → E} (e : ∀ t, HasDerivAt f (Complex.I • H (f t)) t) (u : f 0 = 0) (t : ℝ) :
    f t = 0 := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have r (x : ℝ) : HasDerivAt (fun t => ‖f t‖^2) 0 x := by
    have z : conj ⟪f x,H (f x)⟫_ℂ = ⟪f x,H (f x)⟫_ℂ := by rw [inner_conj_symm,s]
    have g := congrArg Complex.im z
    rw [Complex.conj_im] at g
    have p : ⟪f x,Complex.I • H (f x)⟫_ℝ = 0 := by
      change (⟪f x,Complex.I • H (f x)⟫_ℂ).re = 0
      rw [inner_smul_right,Complex.I_mul_re]
      linarith
    simpa only [p,mul_zero] using (e x).norm_sq
  have k := is_const_of_deriv_eq_zero (fun x => (r x).differentiableAt) (fun x => (r x).deriv) t 0
  simpa only [u,norm_zero,zero_pow (by decide : 2 ≠ 0),sq_eq_zero_iff,norm_eq_zero] using k

theorem equal (s : ∀ u v, ⟪H u,v⟫_ℂ = ⟪u,H v⟫_ℂ) (A : Device E)
    (eq : ∀ t v, HasDerivAt (fun r => A.U r v) (Complex.I • H (A.U t v)) t) (v : E) (t : ℝ) :
    A.U t v = F.orbit v t := by
  apply sub_eq_zero.mp
  refine uniqueness s (f := fun t => A.U t v - F.orbit v t) ?_ ?_ t
  · intro r
    rw [map_sub,smul_sub]
    exact (eq r v).sub (F.motion v r)
  change A.U 0 v - F.orbit v 0 = 0
  rw [A.origin,F.zero,sub_self]

theorem correlation (v : E) (t : ℝ) :
    ⟪v,F.orbit v t⟫_ℂ = ↑(∫ x, cos (x*t) ∂F.law v) +
      Complex.I*↑(∫ x, sin (x*t) ∂F.law v) := by
  rw [orbit,inner_add_right,inner_smul_right,F.law_complex v (by fun_prop : Continuous
    (fun x => cos (x*t))),F.law_complex v (by fun_prop : Continuous (fun x => sin (x*t)))]
  rfl

end Eval

end Band
end ModularTime.Alarm


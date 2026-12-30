import TorusSharpBargmannBase

/-! # Exact reduction of the one-mode anti-Wick kernel to one real integral -/
noncomputable section
namespace ADM.Quantum.Sharp
open MeasureTheory AntiWick
open scoped Topology Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {f : ℝ → ℝ} {C : ℝ}

private def imaginary (z w : ℂ) (y : ℝ) : ℂ :=
  Complex.exp ((-1:ℂ) * y^2 + (Complex.I * (conj z - w)) * y + 0)

private theorem separate (z w : ℂ) (x y : ℝ) (a : ℂ) :
    ⟪vector z,vector ⟨x,y⟩⟫_ℂ * a * ⟪vector ⟨x,y⟩,vector w⟫_ℂ =
      ((Real.exp (-(‖z‖^2)/2) : ℂ) * Real.exp (-(‖w‖^2)/2) *
        (a * Complex.exp (-(x:ℂ)^2 + (w+conj z)*x))) * imaginary z w y := by
  let c : ℂ := ⟨x,y⟩
  have he : (Real.exp (-(‖c‖^2)/2) : ℂ) ^ 2 = Complex.exp (-(x:ℂ)^2 - (y:ℂ)^2) := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.ofReal_exp,sq,← Complex.exp_add]
    congr 1
    dsimp only [c]
    push_cast
    ring
  have hc : c = (x:ℂ) + y * Complex.I := (Complex.re_add_im c).symm
  rw [vector_overlap,vector_overlap,imaginary]
  calc
    _ = (Real.exp (-(‖z‖^2)/2) : ℂ) * Real.exp (-(‖w‖^2)/2) * a *
      ((Real.exp (-(‖c‖^2)/2) : ℂ) ^ 2 *
        Complex.exp (c * conj z) * Complex.exp (w * conj c)) := by unfold c; ring
    _ = _ := by
      rw [he,hc,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,
        ← Complex.exp_add,← Complex.exp_add,
        show -(x:ℂ)^2 - (y:ℂ)^2 + (x + (y:ℂ) * Complex.I) * conj z +
            w * (x + (y:ℂ) * -Complex.I) =
          (-(x:ℂ)^2 + (w+conj z)*x) +
          ((-1:ℂ) * y^2 + (Complex.I * (conj z-w)) * y + 0) by ring,
        Complex.exp_add]
      ring

private theorem imaginary_integral (z w : ℂ) :
    (∫ y : ℝ, imaginary z w y) =
      (Real.sqrt π : ℂ) * Complex.exp (-((w-conj z)^2)/4) := by
  unfold imaginary
  rw [integral_cexp_quadratic (b := -1) (by norm_num),neg_neg,div_one,
    Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le]
  have he : (0:ℂ) - (Complex.I * (conj z - w)) ^ 2 / (4 * -1) = -((w-conj z)^2)/4 := by
    rw [mul_pow,Complex.I_sq]
    ring
  rw [he]
  push_cast
  rfl

private theorem root_factor :
    (π:ℂ)⁻¹ * (Real.sqrt π : ℂ) = ((Real.sqrt π : ℂ))⁻¹ := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hs : (Real.sqrt π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hm : (Real.sqrt π : ℂ)^2 = π := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt Real.pi_pos.le]
  field_simp
  exact hm

theorem bargmann (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) (z w : ℂ) :
    ⟪vector z, AntiWick.operator (fun y : Unit → ℂ => f (y ()).re)
      (hf.measurable.comp (Complex.continuous_re.measurable.comp (measurable_pi_apply ())))
      (fun y => hC (y ()).re) (vector w)⟫_ℂ = reduced f z w := by
  rw [bargmann_plane hf hC,reduced]
  simp_rw [separate,integral_const_mul,imaginary_integral,integral_mul_const]
  rw [integral_const_mul,← root_factor]
  ring

#print axioms bargmann

end ADM.Quantum.Sharp

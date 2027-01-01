import MomentBase

/-! # The continuous complex extension of the normalized torus mean -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Filter HJ
open scoped Topology Polynomial
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2130

private abbrev period := 2 * Real.pi

private def along (i : Fin 3) : C(Point,ℂ) →L[ℂ] C(Point,ℂ) where
  toFun f := ⟨fun x => ∫ t in (0:ℝ)..period, f (x + t • axis i),
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => f (x + t • axis i)) (by unfold Function.uncurry; fun_prop) 0 period⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    exact intervalIntegral.integral_add
      ((show Continuous (fun t : ℝ => f (x + t • axis i)) by fun_prop).intervalIntegrable 0 period)
      ((show Continuous (fun t : ℝ => g (x + t • axis i)) by fun_prop).intervalIntegrable 0 period)
  map_smul' a f := by
    apply ContinuousMap.ext
    intro x
    exact intervalIntegral.integral_const_mul a (fun t : ℝ => f (x + t • axis i))
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop

private theorem along_apply (i : Fin 3) (f : C(Point,ℂ)) (x : Point) :
    along i f x = ∫ t in (0:ℝ)..period, f (x + t • axis i) := rfl

def mean : C(Point,ℂ) →L[ℂ] ℂ :=
  ((period:ℂ)^3)⁻¹ • ((ContinuousMap.evalCLM ℂ (0:Point)).comp
    ((along 0).comp ((along 1).comp (along 2))))

theorem mean_apply (f : C(Point,ℂ)) :
    mean f =
      (∫ a in (0:ℝ)..2 * Real.pi, ∫ b in (0:ℝ)..2 * Real.pi, ∫ c in (0:ℝ)..2 * Real.pi,
        f ![a,b,c]) / ((2 * Real.pi:ℝ):ℂ) ^ 3 := by
  have coords (a b c : ℝ) :
      (0 : Point) + a • axis 0 + b • axis 1 + c • axis 2 = ![a,b,c] := by
    funext k
    fin_cases k <;> simp [axis]
  change ((period:ℂ)^3)⁻¹ * along 0 (along 1 (along 2 f)) 0 = _
  simp only [along_apply,coords,div_eq_inv_mul]

theorem mean_real (f : R) : mean (asComplex f) = (avg f : ℂ) := by
  rw [mean_apply,avg_apply]
  simp only [asComplex_apply,intervalIntegral.integral_ofReal,Complex.ofReal_div,
    Complex.ofReal_pow]

#print axioms mean_apply
#print axioms mean_real
end ADM.Quantum.Response.Mellin

import ModularTime.Smoothed

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

variable {c : ℝ → ℂ} (d : Differentiable ℝ c)
    (g : ∀ s t, 0 ≤ s → 0 ≤ t → c (s+t) = c s * c t)

include d g

theorem slope {s : ℝ} (a : 0 ≤ s) :
    HasDerivAt c (c s * deriv c 0) s := by
  have k := (((d 0).hasDerivAt.const_mul (c s)).hasDerivWithinAt
    (s := Ici 0) |>.congr (f₁ := fun t => c (s+t))
      (fun t h => g s t a h) (g s 0 a le_rfl))
  have v := ((d (s+0)).hasDerivAt.comp_const_add s 0).hasDerivWithinAt
    (s := Ici 0)
  have e := (k.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (v.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [add_zero] at e
  rw [e]
  exact (d s).hasDerivAt

theorem flat {s : ℝ} (a : 0 ≤ s) :
    HasDerivAt (fun t : ℝ => c t * Complex.exp (-deriv c 0 * t)) 0 s := by
  have m := ((hasDerivAt_id' s).ofReal_comp.const_mul (-deriv c 0)).cexp
  convert (slope d g a).mul m using 1
  push_cast
  ring

theorem basic_exp (o : c 0 = 1) {s : ℝ} (a : 0 ≤ s) :
    c s = Complex.exp (deriv c 0 * s) := by
  let f := fun t : ℝ => c t * Complex.exp (-deriv c 0 * t)
  have k : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt f 0 (Ici 0) t :=
    fun _ h => (flat d g h).hasDerivWithinAt
  have v : f s = f 0 := by
    apply (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ) (fun t h => (k t h).differentiableWithinAt) _ a (mem_Ici.mpr (le_refl (0:ℝ)))
    intro t h
    rw [((hasDerivWithinAt_iff_hasFDerivWithinAt.mp (k t h)).fderivWithin
      (uniqueDiffOn_Ici 0 t h))]
    apply ContinuousLinearMap.ext
    intro x
    change x • (0:ℂ) = 0
    exact smul_zero _
  simp [f,o,neg_mul,Complex.exp_neg] at v
  exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp (by rwa [div_eq_mul_inv])

end ModularTime.RayModel
end

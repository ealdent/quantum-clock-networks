import ModularTime.SumDerivative

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

variable {c w : ℝ → ℂ}

theorem extend {p q : ℝ → ℂ} (a : Continuous p) (b : Continuous q)
    (h : p =ᵐ[line] q) : EqOn p q (Ici 0) := by
  rw [← closure_Ioi]
  exact (Measure.eqOn_open_of_ae_eq h isOpen_Ioi a.continuousOn b.continuousOn).closure a b

theorem all_plus (a : Continuous c) (h : plus c) {x y : ℝ} (l : 0 ≤ x) (r : 0 ≤ y) :
    c (x+y) = c x + c y := by
  apply extend (p := fun x => c (x+y)) (q := fun x => c x + c y) (by fun_prop) (by fun_prop) _ l
  filter_upwards [h] with s k
  exact extend (p := fun y => c (s+y)) (q := fun y => c s + c y)
    (by fun_prop) (by fun_prop) k r

theorem slope_plus (d : Differentiable ℝ c) (h : plus c) {s : ℝ} (a : 0 ≤ s) :
    HasDerivAt c (deriv c 0) s := by
  have k := (((d 0).hasDerivAt.const_add (c s)).hasDerivWithinAt
    (s := Ici 0) |>.congr (f₁ := fun t => c (s+t))
      (fun t w => all_plus d.continuous h a w) (all_plus d.continuous h a le_rfl))
  have v := ((d (s+0)).hasDerivAt.comp_const_add s 0).hasDerivWithinAt (s := Ici 0)
  have e := (k.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (v.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [add_zero] at e
  rw [e]
  exact (d s).hasDerivAt

theorem linear {s : ℝ} (d : Differentiable ℝ c) (h : plus c) (a : 0 ≤ s) :
    c s = deriv c 0 * s := by
  let f := fun t : ℝ => c t - deriv c 0 * t
  have k : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt f 0 (Ici 0) t := by
    intro t z
    have q := (slope_plus d h z).sub ((hasDerivAt_id' t).ofReal_comp.const_mul (deriv c 0))
    simpa [f] using q.hasDerivWithinAt (s := Ici 0)
  have v : f s = f 0 := by
    apply (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ) (fun t u => (k t u).differentiableWithinAt) _ a (mem_Ici.mpr (le_refl (0:ℝ)))
    intro t u
    rw [((hasDerivWithinAt_iff_hasFDerivWithinAt.mp (k t u)).fderivWithin
      (uniqueDiffOn_Ici 0 t u))]
    apply ContinuousLinearMap.ext
    intro x
    change x • (0:ℂ) = 0
    exact smul_zero _
  have b := all_plus d.continuous h (x := 0) (y := 0) le_rfl le_rfl
  have j : c 0 = 0 := by simp at b;exact b
  simpa [f,j,sub_eq_zero] using v

theorem additive (l : LocallyIntegrable w volume) (h : plus w) :
    ∃ b : ℂ, ∀ᵐ x ∂line, w x = b * x := by
  obtain ⟨c,d,m⟩ := smooth_version l h
  refine ⟨deriv c 0,?_⟩
  filter_upwards [m,ae_restrict_mem measurableSet_Ioi] with x e p
  rw [e,linear d (joint h m) (le_of_lt p)]

end ModularTime.RayModel
end

import ModularTime.MomentValues

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

variable {f : ℝ → ℂ} {A z : ℂ}

theorem negative (k : A ≠ 0) (e : ∀ᵐ x ∂line, f x = A * Complex.exp (z*x))
    (i : Integrable (fun x => ‖f x‖^2) line) : z.re < 0 := by
  by_contra! m
  have w : Integrable (fun _ => ‖A‖^2) line := by
    refine i.mono' aestronglyMeasurable_const ?_
    filter_upwards [e,ae_restrict_mem measurableSet_Ioi] with x v p
    rw [v,norm_mul,Complex.norm_exp,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply le_mul_of_one_le_right (norm_nonneg _)
    rw [Real.one_le_exp_iff,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_nonneg m (le_of_lt p)
  haveI := (integrable_const_iff.mp w).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr k))
  have v := measure_lt_top line univ
  rw [line,Measure.restrict_apply_univ,Real.volume_Ioi] at v
  exact (lt_irrefl _) v

theorem jet_int (h : z.re < 0) :
    Integrable (fun x : ℝ => ‖(x:ℂ) * Complex.exp (z*x)‖^2) line := by
  have r : 0 < -2*z.re := by linarith
  have b := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ)<3 by norm_num) r
  have p : 0 < (1 / (-2*z.re)) ^ (3:ℝ) * Real.Gamma 3 := by positivity
  rw [← b] at p
  by_contra u
  have v : (∫ x, ‖(x:ℂ) * Complex.exp (z*x)‖^2 ∂line) = 0 := integral_undef u
  apply p.ne'
  refine Eq.trans ?_ v
  apply integral_congr_ae
  filter_upwards with x
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.norm_exp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,sq (Real.exp _),← Real.exp_add,
    show (3:ℝ)-1 = (↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  ring_nf

def second (f : ℝ → ℂ) (A : ℂ) := ∃ g : ℝ → ℂ,
  Measurable g ∧ LocallyIntegrable g volume ∧ Integrable (fun x => ‖g x‖^2) line ∧
  tangent A f 0 g ∧ ¬ ∀ᵐ x ∂line, g x = 0

/-- Among passing rays, precisely the vacuum has no second tangent
direction. The additional vector has zero vacuum component. -/
theorem distinguished (k : A ≠ 0) (p : square A f) (m : Measurable f)
    (l : LocallyIntegrable f volume) (i : Integrable (fun x => ‖f x‖^2) line) :
    ¬second f A ↔ ∀ᵐ x ∂line, f x = 0 := by
  constructor
  · intro b
    by_contra w
    obtain ⟨_,z,e⟩ := passing p m l w
    let g := fun x : ℝ => (x:ℂ)*Complex.exp (z*x)
    have a : Continuous g := by unfold g;fun_prop
    have d := a.locallyIntegrable (μ := volume)
    apply b
    refine ⟨g,a.measurable,d,jet_int (negative k e i),(plane k e d).mpr ?_,?_⟩
    · exact ⟨1,Eventually.of_forall fun x => by simp [g]⟩
    intro c
    obtain ⟨x,u,v⟩ := large 0 _ c
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr u.ne') (Complex.exp_ne_zero _) v
  rintro h ⟨g,_,_,_,r,n⟩
  exact n (lone k h r)

end ModularTime.RayModel
end

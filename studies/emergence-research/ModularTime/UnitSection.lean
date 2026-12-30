import ModularTime.ZeroDirection

/-! A compactness estimate for homogeneous tests and the exact normal
component of a chord in a torus of phases. -/
namespace ModularTime.Traces
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ} {T S : J → ℝ} {o : J}
  {F : Dates.Sites d → ℝ} {B : Projection J} {i w : Dates.Sites d}

theorem homogeneous (o : J) (m : ℕ) (z : m ≠ 0) (g : (J → ℂ) → ℝ)
    (c : Continuous g) (n : ∀ v, 0 ≤ g v)
    (s : ∀ v, ∀ t : ℝ, 0 < t → g (t • v) = t^m*g v)
    (pos : ∀ v, v o = 0 → g v = 0 → v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : J → ℂ, v o = 0 → ‖v‖^m ≤ C*g v := by
  let K := Metric.sphere (0 : J → ℂ) 1 ∩ {v | v o = 0}
  have k : IsCompact K := (isCompact_sphere _ _).inter_right
    (isClosed_eq (continuous_apply _) continuous_const)
  obtain ⟨C,p,l⟩ := Stability.ratio (p := fun _ => (1:ℝ)) k continuous_const c
    (fun x _ => n x) (fun x e h => by
      have u := e.1
      simp [pos x e.2 h] at u)
  refine ⟨C,p,fun v h => ?_⟩
  by_cases a : v = 0
  · subst v
    simp only [norm_zero,zero_pow z]
    exact mul_nonneg p.le (n 0)
  have t := norm_pos_iff.mpr a
  have e : (‖v‖⁻¹:ℝ) • v ∈ K := by
    simp [K,h,norm_smul,t.ne']
  have w := l _ e
  rw [s _ _ (by positivity),inv_pow,← div_eq_inv_mul,← mul_div_assoc,lt_div_iff₀
    (by positivity),one_mul] at w
  exact w.le

omit [Fintype J] in
theorem normal_scale (x v : J → ℂ) (t : ℝ) :
    normal x (t • v) = t • normal x v := by
  funext i
  simp [normal,Complex.real_smul, mul_assoc]

omit [Fintype J] in
theorem square_scale (v : J → ℂ) (t : ℝ) :
    squares (t • v) = (t^2) • squares v := by
  funext i
  rw [squares,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Complex.ofReal_mul]
  rfl

variable {y z : J → ℂ}

omit [Fintype J] in
theorem exact_normal (a : y ∈ torus J) (b : z ∈ torus J) (j : J) :
    normal y (z-y) j = -(‖(z-y) j‖^2)/2 := by
  have h := a j
  have k := b j
  have d (x : ℂ) (p : ‖x‖ = 1) : x.re*x.re+x.im*x.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,p,one_pow]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [normal]
  nlinarith [d _ h,d _ k]

theorem quadratic (a : y ∈ torus J) (b : z ∈ torus J) :
    ‖normal y (z-y)‖ ≤ ‖z-y‖^2 := by
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun j => ?_
  rw [exact_normal a b,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _)]
  have k := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (z-y) j) 2
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

end
end ModularTime.Traces

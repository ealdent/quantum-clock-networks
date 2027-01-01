import Portrait

/- **Operators for classical observables.** A classical observable is a function of the classical state. It gives an operator on the quantum states: multiply the portrait by the function, and go back to the nearest quantum state. The mean value of the operator is the mean value of the function in the portrait. So whatever is positive for all classical states is positive in the quantum theory as well. -/
namespace Answers
open MeasureTheory Filter Topology Fading Portrait
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- A classical observable that is continuous and has a bound. -/
def Mild (F : (ι → ℂ) → ℂ) : Prop := Continuous F ∧ ∃ C, ∀ z, ‖F z‖ ≤ C

theorem times_in {F : (ι → ℂ) → ℂ} (hF : Mild F) (x : Canvas ι) : MemLp (fun z => F z * x z) 2 (area ι) := by
  obtain ⟨c, C, hC⟩ := hF
  refine (Lp.memLp x).of_le_mul (c := C) (c.aestronglyMeasurable.mul (Lp.memLp x).1) (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

/-- To multiply with a classical observable. -/
noncomputable def times (F : (ι → ℂ) → ℂ) (hF : Mild F) : Canvas ι →L[ℂ] Canvas ι :=
  LinearMap.mkContinuous {
    toFun := fun x => MemLp.toLp _ (times_in hF x)
    map_add' := fun x y => by
      refine Lp.ext ?_
      filter_upwards [(times_in hF (x + y)).coeFn_toLp, (times_in hF x).coeFn_toLp, (times_in hF y).coeFn_toLp, Lp.coeFn_add x y, Lp.coeFn_add (MemLp.toLp _ (times_in hF x)) (MemLp.toLp _ (times_in hF y))] with z h1 h2 h3 h4 h5
      rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
    map_smul' := fun a x => by
      refine Lp.ext ?_
      filter_upwards [(times_in hF (a • x)).coeFn_toLp, (times_in hF x).coeFn_toLp, Lp.coeFn_smul a x, Lp.coeFn_smul a (MemLp.toLp _ (times_in hF x))] with z h1 h2 h3 h4
      rw [RingHom.id_apply, h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring } hF.2.choose fun x => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(times_in hF x).coeFn_toLp] with z h
    show ‖MemLp.toLp _ (times_in hF x) z‖ ≤ _
    rw [h, norm_mul]
    exact mul_le_mul_of_nonneg_right (hF.2.choose_spec z) (norm_nonneg _)

theorem times_is {F : (ι → ℂ) → ℂ} (hF : Mild F) (x : Canvas ι) : times F hF x =ᵐ[area ι] fun z => F z * x z := (times_in hF x).coeFn_toLp

/-- **The operator of a classical observable.** The portrait is multiplied by the observable. The result is brought back to the quantum states in the shortest way. -/
noncomputable def seen (F : (ι → ℂ) → ℂ) (hF : Mild F) : State ι →L[ℂ] State ι := (room ι).orthogonalProjection.comp ((times F hF).comp (room ι).subtypeL)

theorem seen_field {F : (ι → ℂ) → ℂ} (hF : Mild F) (x y : State ι) : ⟪x, seen F hF y⟫_ℂ = ⟪(x : Canvas ι), times F hF y⟫_ℂ := by
  show ⟪x, (room ι).orthogonalProjection (times F hF y)⟫_ℂ = _
  exact Submodule.inner_orthogonalProjection_eq_of_mem_left x _

/-- **The mean value of the operator is the mean value of the observable** in the portrait. -/
theorem seen_inner {F : (ι → ℂ) → ℂ} (hF : Mild F) (x y : State ι) : ⟪x, seen F hF y⟫_ℂ = ∫ z, conj (look x z) * (F z * look y z) ∂(area ι) := by
  rw [seen_field, field_inner]
  refine integral_congr_ae ?_
  filter_upwards [look_is x, times_is hF (y : Canvas ι), look_is y] with z h1 h2 h3
  rw [h1, h2, h3]

theorem seen_look {F : (ι → ℂ) → ℂ} (hF : Mild F) (x : State ι) (w : ι → ℂ) : look (seen F hF x) w = ∫ z, conj (bell w z) * (F z * look x z) ∂(area ι) := by
  rw [look, seen_field]
  show ⟪drawn w, _⟫_ℂ = _
  rw [drawn_inner]
  refine integral_congr_ae ?_
  filter_upwards [times_is hF (x : Canvas ι), look_is x] with z h1 h2
  rw [h1, h2]

/-- **The square of an operator stays below the square of the observable.** -/
theorem seen_square {F : (ι → ℂ) → ℂ} (hF : Mild F) (x : State ι) : ‖seen F hF x‖ ^ 2 ≤ ∫ z, ‖F z‖ ^ 2 * ‖look x z‖ ^ 2 ∂(area ι) := by
  have a : ‖seen F hF x‖ ≤ ‖times F hF x‖ := (room ι).norm_orthogonalProjection_apply_le _
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ?_
  have h := own (times F hF (x : Canvas ι))
  rw [field_inner] at h
  have e : ∫ z, conj (times F hF x z) * times F hF x z ∂(area ι) = ((∫ z, ‖F z‖ ^ 2 * ‖look x z‖ ^ 2 ∂(area ι) : ℝ) : ℂ) := by
    refine (integral_congr_ae ?_).trans integral_ofReal
    filter_upwards [times_is hF (x : Canvas ι), look_is x] with z h1 h2
    show _ = ((‖F z‖ ^ 2 * ‖look x z‖ ^ 2 : ℝ) : ℂ)
    rw [h1, h2, Complex.conj_mul', norm_mul]
    push_cast; ring
  rw [e] at h
  exact (Complex.ofReal_inj.mp h).symm.le

theorem seen_le {F : (ι → ℂ) → ℂ} (hF : Mild F) {C : ℝ} (C0 : 0 ≤ C) (h : ∀ z, ‖F z‖ ≤ C) : ‖seen F hF‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ C0 fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ((seen_square hF x).trans ?_)
  rw [mul_pow, state_norm, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) ((look_square x).const_mul _) (Eventually.of_forall fun z => ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h z) 2) (sq_nonneg _)

omit [Fintype ι] in
theorem Mild.sub_const {F : (ι → ℂ) → ℂ} (hF : Mild F) (a : ℂ) : Mild fun z => F z - a := by
  obtain ⟨c, C, hC⟩ := hF
  exact ⟨c.sub continuous_const, C + ‖a‖, fun z => (norm_sub_le _ _).trans (add_le_add_right (hC z) _)⟩

/-- **How sharp an observable is.** The distance from the number `a` is at most the mean distance in the portrait. -/
theorem seen_sharp {F : (ι → ℂ) → ℂ} (hF : Mild F) (a : ℂ) (x : State ι) : ‖seen F hF x - a • x‖ ^ 2 ≤ ∫ z, ‖F z - a‖ ^ 2 * ‖look x z‖ ^ 2 ∂(area ι) := by
  have e : seen F hF x - a • x = seen _ (hF.sub_const a) x := by
    refine ext_inner_left ℂ fun y => ?_
    have i : ∀ {G : (ι → ℂ) → ℂ} (_ : Mild G), Integrable (fun z => conj (look y z) * (G z * look x z)) (area ι) := fun {G} hG => by
      have m : MemLp (fun z => G z * look x z) 2 (area ι) := (times_in hG x).ae_eq (by filter_upwards [look_is x] with z h; rw [h])
      have h := L2.integrable_inner (𝕜 := ℂ) (y : Canvas ι) m.toLp
      refine h.congr ?_
      filter_upwards [look_is y, m.coeFn_toLp] with z h1 h2
      rw [RCLike.inner_apply, h1, h2, mul_comm]
    have i1 : Integrable (fun z => a * (conj (look y z) * look x z)) (area ι) := by
      have h := (i (G := fun _ => 1) ⟨continuous_const, 1, fun _ => norm_one.le⟩).const_mul a
      simpa only [one_mul] using h
    rw [inner_sub_right, inner_smul_right, seen_inner, seen_inner, state_inner, ← integral_const_mul, ← integral_sub (i hF) i1]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [e]
  exact seen_square _ x

theorem seen_self {F : (ι → ℂ) → ℂ} (hF : Mild F) (real : ∀ z, conj (F z) = F z) : IsSelfAdjoint (seen F hF) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  show ⟪seen F hF x, y⟫_ℂ = ⟪x, seen F hF y⟫_ℂ
  rw [← inner_conj_symm, seen_inner, seen_inner, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show conj (conj (look y z) * (F z * look x z)) = conj (look x z) * (F z * look y z)
  rw [map_mul, map_mul, Complex.conj_conj, real]
  ring

#print axioms times_in
#print axioms times_is
#print axioms seen_field
#print axioms seen_inner
#print axioms seen_look
#print axioms seen_square
#print axioms seen_le
#print axioms Mild.sub_const
#print axioms seen_sharp
#print axioms seen_self
end Answers

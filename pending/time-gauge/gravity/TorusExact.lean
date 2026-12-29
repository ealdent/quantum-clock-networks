import PeriodicSpace
import FluxPairing

/-!
# Exact fluxes on the smooth three-torus

Along each circle, the first moment of translates gives a periodic
primitive modulo the circle mean. It commutes with every partial
derivative, so it preserves the Gauss constraint. Removing three
successive minus curls leaves a constant field. Stokes identifies that
constant as the original field's mean.
-/

noncomputable section
open scoped ContDiff Topology
open MeasureTheory Filter Asymptotics

namespace TorusSpace

private abbrev L := 2 * Real.pi

section Moment

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform control of the derivative on a compact integration interval
lets us integrate the first-order error bound. -/
private theorem integral_derivative {g : Point → ℝ → V} {A : Point → ℝ → Point →L[ℝ] V}
    (hg : ∀ x, Continuous (g x)) (hA : Continuous (Function.uncurry A))
    (hd : ∀ x t, HasFDerivAt (fun y => g y t) (A x t) x) (x : Point) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..L, g y t) (∫ t in (0 : ℝ)..L, A x t) x := by
  have hAx : Continuous (A x) := hA.comp (Continuous.prodMk_right x)
  have hint (y) := (hg y).intervalIntegrable (μ := volume) 0 L
  rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have hu : ∀ᶠ y in 𝓝 x, ∀ t ∈ Set.uIcc 0 L, ‖A y t - A x t‖ < ε / L := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually
    intro t _
    have hc : Continuous (fun z : Point × ℝ => ‖A z.1 z.2 - A x z.2‖) :=
      (hA.sub (hAx.comp continuous_snd)).norm
    apply (hc.tendsto (x, t)).eventually (gt_mem_nhds _)
    simpa only [sub_self, norm_zero] using div_pos hε Real.two_pi_pos
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hap : Continuous (fun t => A x t (y - x)) := hAx.clm_apply continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply (hAx.intervalIntegrable 0 L),
    ← intervalIntegral.integral_sub (hint y) (hint x),
    ← intervalIntegral.integral_sub ((hint y).sub (hint x)) (hap.intervalIntegrable 0 L)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε / L * ‖y - x‖) ?_).trans_eq ?_
  · intro t ht
    exact (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun z => g z t) (f' := fun z => A z t) (φ := A x t)
      (fun z _ => (hd z t).hasFDerivWithinAt)
      (fun z hz => (hb hz t (Set.uIoc_subset_uIcc ht)).le) (Metric.mem_ball_self hr) hy
  · rw [sub_zero, abs_of_pos Real.two_pi_pos, mul_right_comm,
      div_mul_cancel₀ _ Real.two_pi_pos.ne']

/-- The unnormalized first moment along coordinate i. The codomain
varies so the same formula also applies to every successive derivative. -/
private def moment (i : Fin 3) (f : Point → V) (x : Point) : V :=
  ∫ t in (0 : ℝ)..L, t • f (x + t • axis i)

private theorem moment_derivative (i : Fin 3) {f : Point → V} (hf : ContDiff ℝ ∞ f) (x : Point) :
    HasFDerivAt (moment i f) (moment i (fderiv ℝ f) x) x := by
  obtain ⟨h, h'⟩ := contDiff_infty_iff_fderiv.mp hf
  have hc := h'.continuous
  apply integral_derivative (g := fun y t => t • f (y + t • axis i))
    (A := fun y t => t • fderiv ℝ f (y + t • axis i))
  · intro y
    exact continuous_id.smul (hf.continuous.comp (by fun_prop))
  · unfold Function.uncurry
    fun_prop
  · intro y t
    exact ((hasFDerivAt_comp_add_right (t • axis i)).mpr (h _).hasFDerivAt).const_smul t

private theorem moment_smooth (i : Fin 3) {f : Point → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (moment i f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing V with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (moment_derivative i hf x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (moment_derivative i hf x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (moment i f) = moment i (fderiv ℝ f) from
      funext fun x => (moment_derivative i hf x).fderiv]
    exact ih (contDiff_infty_iff_fderiv.mp hf).2

end Moment

private theorem moment_integrable (i : Fin 3) (f : R) (x : Point) :
    IntervalIntegrable (fun t : ℝ => t • eval (x + t • axis i) f) volume 0 L :=
  (continuous_id.smul ((smooth f).continuous.comp (by fun_prop))).intervalIntegrable 0 L

/-- First moments preserve periodicity in all three directions. -/
private def firstMoment (i : Fin 3) : R →ₗ[ℝ] R where
  toFun f := ⟨moment i (fun x => eval x f), moment_smooth i (smooth f), by
    intro j x
    unfold moment
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [add_right_comm x (L • axis j) (t • axis i)]
    exact congrArg (fun a : ℝ => t • a) (periodic f j (x + t • axis i))⟩
  map_add' f g := by
    apply eval_ext
    intro x
    change moment i (fun y => eval y (f + g)) x =
      moment i (fun y => eval y f) x + moment i (fun y => eval y g) x
    simp only [moment, map_add, smul_add]
    exact intervalIntegral.integral_add (moment_integrable i f x) (moment_integrable i g x)
  map_smul' r f := by
    apply eval_ext
    intro x
    change moment i (fun y => eval y (r • f)) x = r • moment i (fun y => eval y f) x
    simp only [moment, map_smul, smul_comm _ r, intervalIntegral.integral_smul]

private theorem d_firstMoment (i j : Fin 3) (f : R) :
    chart.d j (firstMoment i f) = firstMoment i (chart.d j f) := by
  apply eval_ext
  intro x
  rw [d_eval]
  change fderiv ℝ (moment i (fun y => eval y f)) x (axis j) =
    moment i (fun y => eval y (chart.d j f)) x
  rw [(moment_derivative i (smooth f) x).fderiv]
  have hc := (contDiff_infty_iff_fderiv.mp (smooth f)).2.continuous
  have hi : Continuous (fun t : ℝ => t • fderiv ℝ (fun y => eval y f) (x + t • axis i)) :=
    continuous_id.smul (hc.comp (by fun_prop))
  unfold moment
  rw [ContinuousLinearMap.intervalIntegral_apply (hi.intervalIntegrable 0 L)]
  rfl

/-- The derivative of t f' - f is t f''. Both f and f' are periodic,
so the boundary term is precisely the period times f' at the basepoint. -/
private theorem firstMoment_second (i : Fin 3) (f : R) :
    firstMoment i (chart.d i (chart.d i f)) = L • chart.d i f := by
  apply eval_ext
  intro x
  let F (t : ℝ) := t * eval (x + t • axis i) (chart.d i f) - eval (x + t • axis i) f
  have hd (t : ℝ) :
      HasDerivAt F (t • eval (x + t • axis i) (chart.d i (chart.d i f))) t := by
    simpa only [one_mul, add_sub_cancel_left, smul_eq_mul] using
      ((hasDerivAt_id' t).mul (hasDerivAt_axis i (chart.d i f) x t)).sub (hasDerivAt_axis i f x t)
  rw [map_smul]
  change (∫ t in (0 : ℝ)..L, t • eval (x + t • axis i) (chart.d i (chart.d i f))) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (moment_integrable i (chart.d i (chart.d i f)) x)]
  simp only [F, L, periodic f i x, periodic (chart.d i f) i x, zero_smul, add_zero,
    zero_mul, smul_eq_mul]
  abel

/-- Apply the normalized moment to each component. Commuting it through
the divergence preserves the Gauss constraint. -/
private def primitiveFlux (i : Fin 3) (E : chart.Flux) : chart.Flux :=
  ⟨fun j => L⁻¹ • firstMoment i (E.val j), by
    change chart.div (fun j => L⁻¹ • firstMoment i (E.val j)) = 0
    simp only [Electric.Chart.div, Derivation.map_smul, d_firstMoment,
      ← Finset.smul_sum, ← map_sum]
    change L⁻¹ • firstMoment i (chart.div E.val) = 0
    rw [chart.gauss E, map_zero, smul_zero]⟩

private def basisField (i : Fin 3) : Electric.Vec R := fun j => if i = j then 1 else 0

private theorem move_basisField (i : Fin 3) (E : chart.Flux) (j : Fin 3) :
    (chart.move (basisField i) E).val j = chart.d i (E.val j) := by
  change chart.drag (basisField i) E.val j = _
  have hz (a b : Fin 3) : chart.d a (basisField i b) = 0 := by
    unfold basisField
    split <;> simp [Derivation.map_one_eq_zero]
  simp only [Electric.Chart.drag, Electric.Chart.br, Electric.Chart.dir, Electric.Chart.div,
    Pi.add_apply, Pi.smul_apply, hz, mul_zero, Finset.sum_const_zero, sub_zero, smul_eq_mul,
    zero_mul, add_zero]
  simp [basisField, ite_mul]

private def circlePotential (i : Fin 3) (E : chart.Flux) : Electric.Vec R :=
  Electric.cross (basisField i) (primitiveFlux i E).val

/-- Remove the variation along the i-th circle by subtracting a minus curl. -/
private def project (i : Fin 3) (E : chart.Flux) : chart.Flux :=
  E - chart.rot (circlePotential i E)

private theorem project_apply (i : Fin 3) (E : chart.Flux) (j : Fin 3) :
    (project i E).val j = E.val j - L⁻¹ • firstMoment i (chart.d i (E.val j)) := by
  rw [project, circlePotential, chart.rot_move, Submodule.coe_sub, Pi.sub_apply, move_basisField]
  change E.val j - chart.d i (L⁻¹ • firstMoment i (E.val j)) = _
  rw [Derivation.map_smul, d_firstMoment]

private theorem d_project (i : Fin 3) (E : chart.Flux) (j : Fin 3) :
    chart.d i ((project i E).val j) = 0 := by
  rw [project_apply, map_sub, Derivation.map_smul, d_firstMoment, firstMoment_second,
    inv_smul_smul₀ Real.two_pi_pos.ne', sub_self]

private theorem d_project_of_zero (i k : Fin 3) (E : chart.Flux) (j : Fin 3)
    (h : chart.d k (E.val j) = 0) : chart.d k ((project i E).val j) = 0 := by
  have h0 : L⁻¹ • (0 : R) = 0 := by
    apply eval_ext
    intro x
    rw [map_smul, map_zero, smul_zero]
  rw [project_apply, map_sub, Derivation.map_smul, d_firstMoment, chart.commute k i, h,
    map_zero, map_zero, h0, sub_zero]

private def reduced (E : chart.Flux) : chart.Flux := project 2 (project 1 (project 0 E))

private theorem d_reduced (E : chart.Flux) (j k : Fin 3) :
    chart.d k ((reduced E).val j) = 0 := by
  unfold reduced
  fin_cases k
  · exact d_project_of_zero _ _ _ _ (d_project_of_zero _ _ _ _ (d_project _ _ _))
  · exact d_project_of_zero _ _ _ _ (d_project _ _ _)
  · exact d_project _ _ _

/-- If all coordinate derivatives vanish, the function equals its mean. -/
private theorem scalar_of_d_zero (f : R) (h : ∀ i, chart.d i f = 0) :
    f = algebraMap ℝ R (avg f) := by
  have hd (x : Point) : fderiv ℝ (fun y => eval y f) x = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : (∑ i, v i • axis i) = v := by
      funext j
      simp [Finset.sum_apply, axis, mul_ite]
    rw [← hv, map_sum]
    simp only [map_smul, ← d_eval, h, map_zero, smul_zero, Finset.sum_const_zero,
      ContinuousLinearMap.zero_apply]
  have hc : f = eval 0 f • (1 : R) := by
    apply eval_ext
    intro x
    rw [map_smul, map_one, smul_eq_mul, mul_one]
    exact is_const_of_fderiv_eq_zero (contDiff_infty_iff_fderiv.mp (smooth f)).1 hd x 0
  rw [hc, map_smul, avg_one, smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one]

/-- Every component of a minus curl has vanishing mean by Stokes. -/
theorem avg_rot (A : Electric.Vec R) (i : Fin 3) : avg ((chart.rot A).val i) = 0 := by
  change avg (chart.negCurl A i) = 0
  fin_cases i <;> simp [Electric.Chart.negCurl, stokes]

/-- A periodic potential for the part of E with zero mean. The order of
the circles is fixed here, with no uniqueness claim for the potential. -/
def periodicPotential (E : chart.Flux) : Electric.Vec R :=
  circlePotential 0 E + circlePotential 1 (project 0 E) +
    circlePotential 2 (project 1 (project 0 E))

private theorem subtract_three {M : Type} [AddCommGroup M] (x a b c : M) :
    x - a - b - c = x - (a + b + c) := by
  rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub]

/-- Every Gauss field is its constant mean plus a minus curl. -/
theorem flux_decomposition (E : chart.Flux) (i : Fin 3) :
    E.val i = algebraMap ℝ R (avg (E.val i)) + (chart.rot (periodicPotential E)).val i := by
  have h : reduced E = E - chart.rot (periodicPotential E) := by
    rw [periodicPotential, map_add, map_add]
    exact subtract_three E _ _ _
  have hc := scalar_of_d_zero _ (d_reduced E i)
  rw [h, Submodule.coe_sub, Pi.sub_apply, map_sub, avg_rot, sub_zero] at hc
  exact sub_eq_iff_eq_add.mp hc

/-- The three component means are the complete obstruction to a smooth
periodic potential for a divergence-free field. -/
theorem exact_iff (E : chart.Flux) : chart.Exact E ↔ ∀ i, avg (E.val i) = 0 := by
  constructor
  · rintro ⟨A, rfl⟩
    exact avg_rot A
  · intro h
    refine ⟨periodicPotential E, Subtype.ext ?_⟩
    funext i
    have hi := flux_decomposition E i
    rw [h, map_zero, zero_add] at hi
    exact hi.symm

#print axioms avg_rot
#print axioms flux_decomposition
#print axioms exact_iff

end TorusSpace

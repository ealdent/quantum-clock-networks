import Frontiers.path_capacity.extensions.EndpointLaw

/-! The equality case on a continuous interval concerns states, not
parameter values. For any probability law, including singular ones, we
obtain a necessary and sufficient condition. -/
namespace PathMoments.Source
open Real Matrix SignalInfo SignalRead MeasureTheory Finset PathCode PathQubit
open scoped MatrixOrder ComplexOrder
noncomputable section
variable (R : Source Interval 2) (μ : Measure Interval) [IsProbabilityMeasure μ]

def equal_endpoints : Prop :=
  (∀ᵐ t ∂μ, R.state t = R.state start ∨ R.state t = R.state finish) ∧
  μ.real (R.event (R.state start)) = 1/2 ∧ μ.real (R.event (R.state finish)) = 1/2

theorem average_of_ends (a : R.equal_endpoints μ) (ne : R.state start ≠ R.state finish)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (f : Q → V) :
    (∫ t, f (R.state t) ∂μ) = ∑ i, fair i • f (R.state (PathMoments.ends i)) := by
  let u := R.state start
  let v := R.state finish
  have g : (fun t => f (R.state t)) =ᵐ[μ] (fun x =>
      (R.event u).indicator (fun _ => f u) x + (R.event v).indicator (fun _ => f v) x) := by
    filter_upwards [a.1] with x hx
    rcases hx with b|b
    · rw [Set.indicator_of_mem (show x ∈ R.event u from b),
        Set.indicator_of_notMem (show x ∉ R.event v from fun z =>
          ne (b.symm.trans z)),add_zero,b]
    rw [Set.indicator_of_mem (show x ∈ R.event v from b),
      Set.indicator_of_notMem (show x ∉ R.event u from fun z =>
        ne.symm (b.symm.trans z)),zero_add,b]
  rw [integral_congr_ae g,integral_add ((integrable_const _).indicator (R.event_meas _))
    ((integrable_const _).indicator (R.event_meas _)),
    integral_indicator_const _ (R.event_meas _),integral_indicator_const _ (R.event_meas _),
    a.2.1,a.2.2,Fin.sum_univ_two]
  rfl

theorem same_info (a : R.equal_endpoints μ) (ne : R.state start ≠ R.state finish) :
    R.information μ = (R.sample PathMoments.ends).chi fair_pos := by
  symm
  apply R.preserve
  · apply Matrix.ext
    intro i j
    unfold average
    rw [of_apply,R.average_of_ends μ a ne (fun B => B i j)]
    simp only [Ensemble.mix,Matrix.sum_apply,smul_apply,smul_eq_mul,Complex.real_smul,
      sample,Function.comp_apply]
  · have u (x) : R.entropy x = ent (height (R.state x)^2) :=
      state_entropy (R.ps x) (R.tr x)
    simp only [u]
    rw [R.average_of_ends μ a ne (fun B => ent (height B^2))]
    simp only [smul_eq_mul]

theorem optimal_iff {L : ℝ} (h : R.budget L) (lo : 0 < L) (hi : L ≤ π/2) :
    R.information μ = pairInfo (cos L) ↔
      (R.state start).det = 0 ∧ (R.state finish).det = 0 ∧
      turn (R.state start) (R.state finish) = L ∧ R.equal_endpoints μ := by
  constructor
  · intro e
    obtain ⟨p,q,b,_⟩ := R.exact_stat μ h lo hi e (fun _ => 0) continuous_const
    exact ⟨p,q,b,R.concentrated μ h lo hi e,R.fair_events μ h lo hi e⟩
  rintro ⟨p,q,b,r⟩
  have ne : R.state start ≠ R.state finish := by
    intro f; rw [f,turn_self (R.ps _) (R.tr _)] at b;exact lo.ne b
  let T := R.sample PathMoments.ends
  have l : PathCode.cost T = L := by rw [length_two];exact b
  have y := ceiling_iff T fair_pos fair_one l.le lo
  rw [usable,min_eq_left hi] at y
  rw [R.same_info μ r ne]
  refine y.mpr ⟨?_,?_⟩
  · intro i;fin_cases i
    · exact p
    exact q
  rw [pair_value,l]
  ring

end
end PathMoments.Source

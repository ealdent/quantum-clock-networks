import Scatters

/- A universe whose constraint contains one momentum `p` that is not squared: `g + p`. This is so for dust, and if the cosmological constant is a quantity of the universe and not a fixed number. The rest `g` is any energy. -/
namespace Dust
open Kasner MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

/-- The phases of such a momentum cancel each other in the long run. -/
theorem cancel {w : ℝ → ℂ} (cw : Continuous w) (sw : HasCompactSupport w) : Tendsto (fun t : ℝ => ∫ p, phase (t * p) * w p) (comap (fun t : ℝ => |t|) atTop) (𝓝 0) :=
  Departs.fades (μ := (volume : Measure ℝ)) (f := fun p : ℝ => p) (v := fun _ => Real.pi) (d := Real.pi) continuous_id continuous_const (fun p a => by rw [smul_eq_mul])
    (by rw [show {p : ℝ | phase Real.pi = 1} = ∅ from Set.eq_empty_of_forall_notMem fun _ h => FreeField.phase_pi h]; exact measure_empty) cw sw

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] [SFinite ν] {g : Y → ℝ}

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem cont (cg : Continuous g) : Continuous fun q : Y × ℝ => g q.1 + q.2 := by fun_prop

/-- **Every state goes away.** Beside anything else, every state becomes in the long run as different as possible from every given state. -/
theorem leaves (cg : Continuous g) : Untold.Leaves (flow (μ := ν.prod (volume : Measure ℝ)) (cont cg)) LinearIsometry.id := fun x y => by
  let W : Y × ℝ → ℂ := fun q => conj (x q) * y q
  have cW : Continuous W := (Complex.continuous_conj.comp x.2.1).mul y.2.1
  have sW : HasCompactSupport W := y.2.2.mul_left
  have iW : Integrable W (ν.prod (volume : Measure ℝ)) := whole x y
  have iF : ∀ t : ℝ, Integrable (fun q : Y × ℝ => phase (t * (g q.1 + q.2)) * W q) (ν.prod (volume : Measure ℝ)) := fun t => by
    have c : Continuous fun q : Y × ℝ => phase (t * (g q.1 + q.2)) * W q := (phase_cont.comp (by fun_prop)).mul cW
    exact c.integrable_of_hasCompactSupport sW.mul_left
  have e : ∀ t : ℝ, ⟪x, flow (μ := ν.prod (volume : Measure ℝ)) (cont cg) t y⟫_ℂ = ∫ r, phase (t * g r) * (∫ p, phase (t * p) * W (r, p)) ∂ν := fun t => by
    rw [inner_eq]
    have : ∫ q, conj (x q) * flow (μ := ν.prod (volume : Measure ℝ)) (cont cg) t y q ∂(ν.prod (volume : Measure ℝ)) = ∫ q : Y × ℝ, phase (t * (g q.1 + q.2)) * W q ∂(ν.prod (volume : Measure ℝ)) :=
      integral_congr_ae (Eventually.of_forall fun q => mul_left_comm _ _ _)
    rw [this, integral_prod _ (iF t)]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    show ∫ p, phase (t * (g r + p)) * W (r, p) = phase (t * g r) * ∫ p, phase (t * p) * W (r, p)
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    show phase (t * (g r + p)) * W (r, p) = phase (t * g r) * (phase (t * p) * W (r, p))
    rw [mul_add, phase_add, mul_assoc]
  have lim : Tendsto (fun t : ℝ => ∫ r, phase (t * g r) * (∫ p, phase (t * p) * W (r, p)) ∂ν) (comap (fun t : ℝ => |t|) atTop) (𝓝 (∫ _ : Y, (0 : ℂ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => ∫ p, ‖W (r, p)‖) (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => Eventually.of_forall fun r => ?_) iW.integral_norm_prod_left (Eventually.of_forall fun r => ?_)
    · refine (iF t).integral_prod_left.aestronglyMeasurable.congr (Eventually.of_forall fun r => ?_)
      show ∫ p, phase (t * (g r + p)) * W (r, p) = phase (t * g r) * ∫ p, phase (t * p) * W (r, p)
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      show phase (t * (g r + p)) * W (r, p) = phase (t * g r) * (phase (t * p) * W (r, p))
      rw [mul_add, phase_add, mul_assoc]
    · rw [norm_mul, phase_norm, one_mul]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun p => ?_)))
      show ‖phase (t * p) * W (r, p)‖ = ‖W (r, p)‖
      rw [norm_mul, phase_norm, one_mul]
    · have c := cancel (w := fun p => W (r, p)) (cW.comp (by fun_prop)) (HasCompactSupport.intro (sW.image continuous_snd) fun p hp => by
        by_contra h
        exact hp ⟨(r, p), subset_tsupport _ h, rfl⟩)
      have n := tendsto_zero_iff_norm_tendsto_zero.mp c
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (n.congr fun t => by rw [norm_mul, phase_norm, one_mul])
  rw [integral_zero] at lim
  exact lim.congr fun t => (e t).symm

/-- **One time for different questions.** Take a universe with the constraint `g + p`, in any state that solves it. Near any two questions, with `k + 2` and `m + 2` "yes" states, there are two that each tell time and law, and that share one time. -/
theorem share (cg : Continuous g) {ψ : State (ν.prod (volume : Measure ℝ)) →ₗ[ℂ] ℂ} (ne : ψ ≠ 0) (on : ∀ x : State (ν.prod (volume : Measure ℝ)), (∀ q, g q.1 + q.2 = 0 → x q = 0) → ψ x = 0) (k m : ℕ) :
    Dense {p : (Fin (k + 2) → State (ν.prod (volume : Measure ℝ))) × (Fin (m + 2) → State (ν.prod (volume : Measure ℝ))) | Bare.Tells (flow (cont cg)) LinearIsometry.id ψ p.1 ∧ Bare.Tells (flow (cont cg)) LinearIsometry.id ψ p.2 ∧
      Jointly.OneTime (flow (cont cg)) LinearIsometry.id p.1 p.2} :=
  Jointly.pairs (world (μ := ν.prod (volume : Measure ℝ)) (cont cg) on) (fun x => subset_closure ⟨x, rfl⟩) (leaves cg) ne k m

#print axioms cancel
#print axioms leaves
#print axioms share
end Dust

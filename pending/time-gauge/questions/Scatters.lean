import FreeField
import Jointly

/- With one free field beside anything else, every state goes away in the long run. So different questions share one time. -/
namespace Scatters
open Kasner MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

/-- The places where `p ^ 2 - q ^ 2` does not change along its light direction `p = q` have no volume. -/
theorem null_thin : ((volume : Measure ℝ).prod (volume : Measure ℝ)) {z | phase (2 * (z.1 - z.2)) = 1} = 0 := by
  have cl : IsClosed {z : ℝ × ℝ | phase (2 * (z.1 - z.2)) = 1} := isClosed_eq (phase_cont.comp (by fun_prop)) continuous_const
  rw [Measure.measure_prod_null cl.measurableSet]
  refine Eventually.of_forall fun y => ?_
  refine Set.Countable.measure_zero (Set.Countable.mono (s₂ := Set.range fun m : ℤ => y + m * Real.pi) (fun p hp => ?_) (Set.countable_range _)) _
  have h : Complex.exp (-Complex.I * ((2 * (y - p) : ℝ) : ℂ)) = 1 := hp
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨m, ?_⟩
  have := congrArg Complex.im hm
  simp at this
  show y + m * Real.pi = p
  linarith

/-- The phases of a free field cancel each other in the long run. -/
theorem cancel {w : ℝ → ℂ} (cw : Continuous w) (sw : HasCompactSupport w) : Tendsto (fun t : ℝ => ∫ p, phase (t * p ^ 2) * w p) (comap (fun t : ℝ => |t|) atTop) (𝓝 0) := by
  have l := Departs.fades (μ := (volume : Measure ℝ).prod (volume : Measure ℝ)) (f := fun z : ℝ × ℝ => z.1 ^ 2 - z.2 ^ 2) (v := fun z => 2 * (z.1 - z.2)) (d := ((1, 1) : ℝ × ℝ)) (by fun_prop) (by fun_prop)
    (fun z a => by show (z.1 + a * 1) ^ 2 - (z.2 + a * 1) ^ 2 = _; ring) null_thin (w := fun z => w z.1 * conj (w z.2)) ((cw.comp continuous_fst).mul (Complex.continuous_conj.comp (cw.comp continuous_snd)))
    (HasCompactSupport.intro (sw.prod sw) fun z hz => by
      by_contra h
      exact hz ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ fun e => right_ne_zero_of_mul h (by show conj (w z.2) = 0; rw [e, map_zero])⟩)
  have e : ∀ t : ℝ, ∫ z : ℝ × ℝ, phase (t * (z.1 ^ 2 - z.2 ^ 2)) * (w z.1 * conj (w z.2)) ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) = ((‖∫ p, phase (t * p ^ 2) * w p‖ ^ 2 : ℝ) : ℂ) := fun t => by
    have c : ∫ q, conj (phase (t * q ^ 2) * w q) = conj (∫ q, phase (t * q ^ 2) * w q) := integral_conj
    push_cast
    rw [← Complex.mul_conj' (∫ p, phase (t * p ^ 2) * w p), ← c, ← integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show phase (t * (z.1 ^ 2 - z.2 ^ 2)) * (w z.1 * conj (w z.2)) = phase (t * z.1 ^ 2) * w z.1 * conj (phase (t * z.2 ^ 2) * w z.2)
    have p : phase (t * z.1 ^ 2) = phase (t * (z.1 ^ 2 - z.2 ^ 2)) * phase (t * z.2 ^ 2) := by rw [← phase_add]; congr 1; ring
    rw [p, map_mul]
    linear_combination (-(phase (t * (z.1 ^ 2 - z.2 ^ 2)) * w z.1 * conj (w z.2))) * phase_conj (t * z.2 ^ 2)
  have l2 : Tendsto (fun t : ℝ => ‖∫ p, phase (t * p ^ 2) * w p‖ ^ 2) (comap (fun t : ℝ => |t|) atTop) (𝓝 0) := by
    have := (l.congr e).norm
    rw [norm_zero] at this
    exact this.congr fun t => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have l3 := (Real.continuous_sqrt.tendsto _).comp l2
  rw [Real.sqrt_zero] at l3
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (l3.congr fun t => Real.sqrt_sq (norm_nonneg _))

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] [SFinite ν] {g : Y → ℝ}

omit [T2Space Y] [SecondCountableTopology Y] in
/-- **Every state goes away.** With one free field beside anything else, every state becomes in the long run as different as possible from every given state. -/
theorem leaves (cg : Continuous g) : Untold.Leaves (flow (μ := ν.prod (volume : Measure ℝ)) (FreeField.cont cg)) LinearIsometry.id := fun x y => by
  let W : Y × ℝ → ℂ := fun q => conj (x q) * y q
  have cW : Continuous W := (Complex.continuous_conj.comp x.2.1).mul y.2.1
  have sW : HasCompactSupport W := y.2.2.mul_left
  have iW : Integrable W (ν.prod (volume : Measure ℝ)) := whole x y
  have iF : ∀ t : ℝ, Integrable (fun q : Y × ℝ => phase (t * (g q.1 + q.2 ^ 2)) * W q) (ν.prod (volume : Measure ℝ)) := fun t => by
    have c : Continuous fun q : Y × ℝ => phase (t * (g q.1 + q.2 ^ 2)) * W q := (phase_cont.comp (by fun_prop)).mul cW
    exact c.integrable_of_hasCompactSupport sW.mul_left
  have e : ∀ t : ℝ, ⟪x, flow (μ := ν.prod (volume : Measure ℝ)) (FreeField.cont cg) t y⟫_ℂ = ∫ r, phase (t * g r) * (∫ p, phase (t * p ^ 2) * W (r, p)) ∂ν := fun t => by
    rw [inner_eq]
    have : ∫ q, conj (x q) * flow (μ := ν.prod (volume : Measure ℝ)) (FreeField.cont cg) t y q ∂(ν.prod (volume : Measure ℝ)) = ∫ q : Y × ℝ, phase (t * (g q.1 + q.2 ^ 2)) * W q ∂(ν.prod (volume : Measure ℝ)) :=
      integral_congr_ae (Eventually.of_forall fun q => mul_left_comm _ _ _)
    rw [this, integral_prod _ (iF t)]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    show ∫ p, phase (t * (g r + p ^ 2)) * W (r, p) = phase (t * g r) * ∫ p, phase (t * p ^ 2) * W (r, p)
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    show phase (t * (g r + p ^ 2)) * W (r, p) = phase (t * g r) * (phase (t * p ^ 2) * W (r, p))
    rw [mul_add, phase_add, mul_assoc]
  have lim : Tendsto (fun t : ℝ => ∫ r, phase (t * g r) * (∫ p, phase (t * p ^ 2) * W (r, p)) ∂ν) (comap (fun t : ℝ => |t|) atTop) (𝓝 (∫ _ : Y, (0 : ℂ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => ∫ p, ‖W (r, p)‖) (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => Eventually.of_forall fun r => ?_) iW.integral_norm_prod_left (Eventually.of_forall fun r => ?_)
    · refine (iF t).integral_prod_left.aestronglyMeasurable.congr (Eventually.of_forall fun r => ?_)
      show ∫ p, phase (t * (g r + p ^ 2)) * W (r, p) = phase (t * g r) * ∫ p, phase (t * p ^ 2) * W (r, p)
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      show phase (t * (g r + p ^ 2)) * W (r, p) = phase (t * g r) * (phase (t * p ^ 2) * W (r, p))
      rw [mul_add, phase_add, mul_assoc]
    · rw [norm_mul, phase_norm, one_mul]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun p => ?_)))
      show ‖phase (t * p ^ 2) * W (r, p)‖ = ‖W (r, p)‖
      rw [norm_mul, phase_norm, one_mul]
    · have c := cancel (w := fun p => W (r, p)) (cW.comp (by fun_prop)) (HasCompactSupport.intro (sW.image continuous_snd) fun p hp => by
        by_contra h
        exact hp ⟨(r, p), subset_tsupport _ h, rfl⟩)
      have n := tendsto_zero_iff_norm_tendsto_zero.mp c
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (n.congr fun t => by rw [norm_mul, phase_norm, one_mul])
  rw [integral_zero] at lim
  exact lim.congr fun t => (e t).symm

/-- **One time for different questions.** Take a universe with one free field beside anything else, in any state that solves its constraint. Near any two questions, with `k + 2` and `m + 2` "yes" states, there are two that each tell time and law, and that share one time. -/
theorem share (cg : Continuous g) {ψ : State (ν.prod (volume : Measure ℝ)) →ₗ[ℂ] ℂ} (ne : ψ ≠ 0) (on : ∀ x : State (ν.prod (volume : Measure ℝ)), (∀ q, g q.1 + q.2 ^ 2 = 0 → x q = 0) → ψ x = 0) (k m : ℕ) :
    Dense {p : (Fin (k + 2) → State (ν.prod (volume : Measure ℝ))) × (Fin (m + 2) → State (ν.prod (volume : Measure ℝ))) | Bare.Tells (flow (FreeField.cont cg)) LinearIsometry.id ψ p.1 ∧ Bare.Tells (flow (FreeField.cont cg)) LinearIsometry.id ψ p.2 ∧
      Jointly.OneTime (flow (FreeField.cont cg)) LinearIsometry.id p.1 p.2} :=
  Jointly.pairs (world (μ := ν.prod (volume : Measure ℝ)) (FreeField.cont cg) on) (fun x => subset_closure ⟨x, rfl⟩) (leaves cg) ne k m

#print axioms cancel
#print axioms leaves
#print axioms share
end Scatters

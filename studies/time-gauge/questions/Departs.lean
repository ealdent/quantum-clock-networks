import Kasner
import Untold
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/- The expanding universe of Kasner never comes back close to an earlier state. So in this universe the time does not have to be given: it can be read off from the questions. -/
namespace Departs
open MeasureTheory Filter Kasner Typical Untold
open scoped InnerProductSpace Topology ComplexConjugate

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

omit [NormedSpace ℝ X] in
theorem ok {w : X → ℂ} (cw : Continuous w) (sw : HasCompactSupport w) {g : X → ℂ} (cg : Continuous g) : Integrable (fun p => g p * w p) μ :=
  (cg.mul cw).integrable_of_hasCompactSupport sw.mul_left

omit [NormedSpace ℝ X] in
theorem shifted_ok {w : X → ℂ} (cw : Continuous w) (sw : HasCompactSupport w) (d : X) {g : X → ℂ} (cg : Continuous g) : Integrable (fun p => g p * w (p + d)) μ :=
  ok (w := fun p => w (p + d)) (cw.comp (continuous_id.add continuous_const)) (sw.comp_homeomorph (Homeomorph.addRight d)) cg

/-- A small shift changes a state only a little. -/
theorem shift {w : X → ℂ} (cw : Continuous w) (sw : HasCompactSupport w) (d : X) : Tendsto (fun s : ℝ => ∫ p, ‖w (p + s • d) - w p‖ ∂μ) (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := sw.exists_bound_of_continuous cw
  let K : Set X := (fun q : X × ℝ => q.1 - q.2 • d) '' (tsupport w ×ˢ Set.Icc (-1) 1)
  have cK : IsCompact K := (IsCompact.prod sw isCompact_Icc).image (by fun_prop)
  have inK : ∀ s : ℝ, |s| ≤ 1 → ∀ p, p ∉ K → w (p + s • d) = 0 := fun s hs p hp => by
    by_contra h
    exact hp ⟨(p + s • d, s), ⟨subset_tsupport w h, abs_le.mp hs⟩, by simp⟩
  have lim : Tendsto (fun s : ℝ => ∫ p, ‖w (p + s • d) - w p‖ ∂μ) (𝓝 0) (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => 2 * C) (Eventually.of_forall fun s => ?_) ?_ ?_ (Eventually.of_forall fun p => ?_)
    · have a := shifted_ok (μ := μ) cw sw (s • d) (g := fun _ => 1) continuous_const
      have b := ok (μ := μ) cw sw (g := fun _ => 1) continuous_const
      simp only [one_mul] at a b
      exact (a.sub b).norm.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      refine Eventually.of_forall fun p => ?_
      rw [norm_norm]
      by_cases i : p ∈ K
      · rw [Set.indicator_of_mem i]
        have := norm_sub_le (w (p + s • d)) (w p)
        linarith [hC (p + s • d), hC p]
      · have z := inK 0 (by simp) p i
        rw [zero_smul, add_zero] at z
        rw [Set.indicator_of_notMem i, inK s hs.le p i, z, sub_zero, norm_zero]
    · exact (integrable_indicator_iff cK.measurableSet).mpr (integrableOn_const cK.measure_lt_top.ne)
    · have : Continuous fun s : ℝ => ‖w (p + s • d) - w p‖ := by fun_prop
      simpa using this.tendsto 0
  simpa using lim

/-- The mean of the first `n` powers of a phase. -/
noncomputable def mean (n : ℕ) (a : ℝ) : ℂ := (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, phase (j * a)

theorem phase_pow (j : ℕ) (a : ℝ) : phase (j * a) = phase a ^ j := by
  unfold phase; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem mean_le (n : ℕ) (a : ℝ) : ‖mean n a‖ ≤ 1 := by
  by_cases n0 : n = 0
  · simp [mean, n0]
  have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero n0
  unfold mean
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ this, mul_one]
  refine (norm_sum_le _ _).trans ?_
  simp [phase_norm]

theorem mean_lim {a : ℝ} (h : phase a ≠ 1) : Tendsto (fun n => ‖mean n a‖) atTop (𝓝 0) := by
  have p : 0 < ‖phase a - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖phase a - 1‖))
  unfold mean
  simp only [phase_pow]
  rw [geom_sum_eq h, norm_mul, norm_inv, Complex.norm_natCast, norm_div, div_div, div_eq_mul_inv 2, mul_inv, mul_comm (n : ℝ)⁻¹, div_eq_mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, phase_norm, one_pow, norm_one]; norm_num

variable [μ.IsAddRightInvariant] {f v : X → ℝ} {d : X}

/-- **A direction in which the energy is linear is enough.** Let the energy `f` change by `a * v p` if the momenta are shifted by `a` in the direction `d`. In the equation of relativity `d` is a direction of light. Then the phases that
    the symmetry makes cancel each other in the long run. -/
theorem fades (cf : Continuous f) (cv : Continuous v) (null : ∀ p (a : ℝ), f (p + a • d) = f p + a * v p) (thin : μ {p | phase (v p) = 1} = 0) {w : X → ℂ} (cw : Continuous w) (sw : HasCompactSupport w) :
    Tendsto (fun t : ℝ => ∫ p, phase (t * f p) * w p ∂μ) (comap (fun t : ℝ => |t|) atTop) (𝓝 0) := by
  have cph : ∀ t : ℝ, Continuous fun p => phase (t * f p) := fun t => phase_cont.comp (continuous_const.mul cf)
  have cpv : ∀ t : ℝ, Continuous fun p => phase (t * v p) := fun t => phase_cont.comp (continuous_const.mul cv)
  have cm : ∀ n, Continuous fun p => mean n (v p) := fun n => continuous_const.mul (continuous_finset_sum _ fun j _ => cpv j)
  -- The mean of many phases is small almost everywhere.
  have small : Tendsto (fun n => ∫ p, ‖mean n (v p) * w p‖ ∂μ) atTop (𝓝 0) := by
    have : Tendsto (fun n => ∫ p, ‖mean n (v p) * w p‖ ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun p => ‖w p‖) (fun n => (ok cw sw (cm n)).norm.aestronglyMeasurable) ?_ (fun n => Eventually.of_forall fun p => ?_) ?_
      · have := ok (μ := μ) cw sw (g := fun _ => 1) continuous_const
        simp only [one_mul] at this
        exact this.norm
      · rw [norm_norm, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (mean_le _ _)
      · have ae : ∀ᵐ p ∂μ, phase (v p) ≠ 1 := by rw [ae_iff]; simpa using thin
        filter_upwards [ae] with p hp
        have := (mean_lim hp).mul_const ‖w p‖
        rw [zero_mul] at this
        exact this.congr fun n => (norm_mul _ _).symm
    simpa using this
  -- A shift by `j / t` gives the additional phase `j * v p` and changes the state only a little.
  have err : ∀ j : ℕ, ∀ t : ℝ, t ≠ 0 → ‖(∫ p, phase (t * f p) * w p ∂μ) - ∫ p, phase (t * f p) * (phase (j * v p) * w p) ∂μ‖ ≤ ∫ p, ‖w (p + (j / t) • d) - w p‖ ∂μ := fun j t t0 => by
    have e : ∫ p, phase (t * f p) * w p ∂μ = ∫ p, (phase (t * f p) * phase (j * v p)) * w (p + ((j : ℝ) / t) • d) ∂μ := by
      rw [← integral_add_right_eq_self (fun p => phase (t * f p) * w p) (((j : ℝ) / t) • d)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      show phase (t * f (p + _)) * _ = phase (t * f p) * phase (j * v p) * _
      rw [null, ← phase_add]; congr 2; field_simp
    have i₁ := shifted_ok (μ := μ) cw sw (((j : ℝ) / t) • d) ((cph t).mul (cpv j))
    have i₂ := ok (μ := μ) cw sw ((cph t).mul (cpv j))
    have e₂ : ∫ p, phase (t * f p) * (phase (j * v p) * w p) ∂μ = ∫ p, (phase (t * f p) * phase (j * v p)) * w p ∂μ := integral_congr_ae (Eventually.of_forall fun p => (mul_assoc _ _ _).symm)
    rw [e, e₂, ← integral_sub i₁ i₂]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    show ‖_ * _ * _ - _ * _ * _‖ = _
    rw [← mul_sub, norm_mul, norm_mul, phase_norm, phase_norm, one_mul, one_mul]
  have to0 : ∀ j : ℕ, Tendsto (fun t : ℝ => (j : ℝ) / t) (comap (fun t : ℝ => |t|) atTop) (𝓝 0) := fun j => by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have : Tendsto (fun r : ℝ => (j : ℝ) / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    exact (this.comp tendsto_comap).congr fun t => by simp [abs_div]
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨n, hn, n0⟩ := ((small.eventually_lt_const (half_pos e)).and (eventually_gt_atTop 0)).exists
  have n0' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n0.ne'
  have n0r : (0 : ℝ) < n := by exact_mod_cast n0
  have sum0 : Tendsto (fun t : ℝ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ p, ‖w (p + ((j : ℝ) / t) • d) - w p‖ ∂μ) (comap (fun t : ℝ => |t|) atTop) (𝓝 0) := by
    have := (tendsto_finset_sum (Finset.range n) fun j _ => (shift (μ := μ) cw sw d).comp (to0 j)).const_mul (n : ℝ)⁻¹
    simpa using this
  have large : ∀ᶠ t : ℝ in comap (fun t : ℝ => |t|) atTop, t ≠ 0 := by
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with t ht
    exact abs_pos.mp ht
  filter_upwards [sum0.eventually_lt_const (half_pos e), large] with t ht t0
  rw [dist_zero_right]
  set A := ∫ p, phase (t * f p) * w p ∂μ
  have avg : A = (∫ p, phase (t * f p) * (mean n (v p) * w p) ∂μ) + (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, (A - ∫ p, phase (t * f p) * (phase (j * v p) * w p) ∂μ) := by
    have i : ∀ j ∈ Finset.range n, Integrable (fun p => phase (t * f p) * (phase (j * v p) * w p)) μ := fun j _ =>
      (ok (μ := μ) cw sw ((cph t).mul (cpv j))).congr (Eventually.of_forall fun p => mul_assoc _ _ _)
    have m : ∫ p, phase (t * f p) * (mean n (v p) * w p) ∂μ = (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, ∫ p, phase (t * f p) * (phase (j * v p) * w p) ∂μ := by
      rw [← integral_finset_sum _ i, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      show _ * (_ * _ * _) = _ * ∑ j ∈ Finset.range n, _ * (_ * _)
      rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [m, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  have one : ‖∫ p, phase (t * f p) * (mean n (v p) * w p) ∂μ‖ < ε / 2 := by
    refine ((norm_integral_le_integral_norm _).trans (le_of_eq ?_)).trans_lt hn
    exact integral_congr_ae (Eventually.of_forall fun p => by
      show ‖_ * _‖ = _
      rw [norm_mul, phase_norm, one_mul])
  have two : ‖(n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, (A - ∫ p, phase (t * f p) * (phase (j * v p) * w p) ∂μ)‖ < ε / 2 := by
    refine lt_of_le_of_lt ?_ ht
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => err j t t0)) (by positivity)
  rw [avg]
  exact (norm_add_le _ _).trans_lt (by linarith)

variable [μ.IsOpenPosMeasure]

/-- Such a universe never comes back. -/
theorem leaves (cf : Continuous f) (cv : Continuous v) (null : ∀ p (a : ℝ), f (p + a • d) = f p + a * v p) (thin : μ {p | phase (v p) = 1} = 0) : Leaves (flow (μ := μ) cf) LinearIsometry.id := fun x y => by
  have := fades (μ := μ) cf cv null thin (w := fun p => conj (x p) * y p) ((Complex.continuous_conj.comp x.2.1).mul y.2.1) y.2.2.mul_left
  refine this.congr fun t => ?_
  show _ = ∫ p, conj (x p) * (phase (t * f p) * y p) ∂μ
  exact integral_congr_ae (Eventually.of_forall fun p => mul_left_comm _ _ _)

/-- The space of momenta of the universe of Kasner: `n + 1` with positive squares, and one with a negative square. -/
abbrev Momenta (n : ℕ) := (Fin (n + 1) → ℝ) × ℝ
noncomputable abbrev vol (n : ℕ) : Measure (Momenta n) := (volume : Measure (Fin (n + 1) → ℝ)).prod (volume : Measure ℝ)
def cone (n : ℕ) (p : Momenta n) : ℝ := (∑ i, p.1 i ^ 2) - p.2 ^ 2

theorem cone_cont (n : ℕ) : Continuous (cone n) := by unfold cone; fun_prop

/-- The direction of light, and the places where nothing changes along it, have no volume. -/
theorem direction (n : ℕ) : (∀ (p : Momenta n) (a : ℝ), cone n (p + a • ((Pi.single 0 1, 1) : Momenta n)) = cone n p + a * (2 * (p.1 0 - p.2))) ∧ vol n {p | phase (2 * (p.1 0 - p.2)) = 1} = 0 := by
  refine ⟨fun p a => ?_, ?_⟩
  · have e : ∀ i, ((p + a • ((Pi.single 0 1, 1) : Momenta n)).1 i) ^ 2 = p.1 i ^ 2 + (2 * a * p.1 i + a ^ 2) * (Pi.single 0 1 : Fin (n + 1) → ℝ) i := fun i => by
      show (p.1 i + a * (Pi.single 0 1 : Fin (n + 1) → ℝ) i) ^ 2 = _
      by_cases h : i = 0
      · subst h; rw [Pi.single_eq_same]; ring
      · rw [Pi.single_eq_of_ne h]; ring
    unfold cone
    simp only [e]
    rw [Finset.sum_add_distrib]
    have : ∑ i, (2 * a * p.1 i + a ^ 2) * (Pi.single 0 1 : Fin (n + 1) → ℝ) i = 2 * a * p.1 0 + a ^ 2 := by
      rw [Finset.sum_eq_single 0 (fun i _ h => by rw [Pi.single_eq_of_ne h, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]
    rw [this]
    show _ - (p.2 + a * 1) ^ 2 = _
    ring
  · have cl : IsClosed {p : Momenta n | phase (2 * (p.1 0 - p.2)) = 1} := isClosed_eq (phase_cont.comp (by fun_prop)) continuous_const
    rw [Measure.measure_prod_null cl.measurableSet]
    refine Eventually.of_forall fun y => ?_
    refine Set.Countable.measure_zero (Set.Countable.mono (s₂ := Set.range fun m : ℤ => y 0 + m * Real.pi) (fun p hp => ?_) (Set.countable_range _)) _
    have h : Complex.exp (-Complex.I * ((2 * (y 0 - p) : ℝ) : ℂ)) = 1 := hp
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨m, ?_⟩
    have := congrArg Complex.im hm
    simp at this
    show y 0 + m * Real.pi = p
    linarith

theorem cone_leaves (n : ℕ) : Leaves (flow (μ := vol n) (cone_cont n)) LinearIsometry.id := by
  obtain ⟨a, b⟩ := direction n
  exact leaves (v := fun p : Momenta n => 2 * (p.1 0 - p.2)) (d := ((Pi.single 0 1, 1) : Momenta n)) (cone_cont n) (by fun_prop) a b

/-- **Time and its reading in the expanding universe of Kasner.** Take any state that obeys the equation of relativity `∑ y i ^ 2 = p ^ 2`. Near every question with `k + 2` "yes" states there is a question with these two properties. It
    sees time: it supplies the rule that says what is the same state of the rest at different readings, and the rest has a history that obeys Schrödinger's equation and in which it does change. And the time does not have to be
    given with it: whoever knows only the set of the questions `Q r`, without order and without numbers, and how much each two of them differ, finds the same time up to the zero point, the unit and the direction. -/
theorem read (n k : ℕ) {ψ : State (vol n) →ₗ[ℂ] ℂ} (ne : ψ ≠ 0) (on : ∀ x : State (vol n), (∀ p, cone n p = 0 → x p = 0) → ψ x = 0) :
    Dense {q : Fin (k + 2) → State (vol n) | Time (flow (cone_cont n)) LinearIsometry.id ψ q ∧
      ∀ (R : Type) (t : R → ℝ) (Q : R → State (vol n) →L[ℂ] State (vol n)), Function.Bijective t → (∀ r, Q r = asked (flow (cone_cont n)) LinearIsometry.id q (t r)) →
        (∃ κ, Pace.Fits (fun a b => ‖Q a - Q b‖) κ t) ∧ ∀ (κ : ℝ) (t' : R → ℝ), Pace.Fits (fun a b => ‖Q a - Q b‖) κ t' → ∃ a s : ℝ, s ≠ 0 ∧ ∀ r, t' r = a + s * t r} := by
  have w := world (μ := vol n) (cone_cont n) on
  have th : vol n {p | cone n p = 0} = 0 := thin (g := fun y : Fin (n + 1) → ℝ => ∑ i, y i ^ 2) (by fun_prop)
  refine (constraint (cone_cont n) on th ne k).1.mono fun q hq => ⟨hq, fun R t Q bij hQ => ?_⟩
  exact untold w (far w (cone_leaves n) ⟨0, hq.1.ne_zero 0⟩) bij hQ

#print axioms shift
#print axioms mean_lim
#print axioms fades
#print axioms leaves
#print axioms cone_leaves
#print axioms read
end Departs

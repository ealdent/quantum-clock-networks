import SplitPaths

/-!
# Fixed translations on the periodic cover

Spatial derivatives and all finite-order first variations commute with
a fixed displacement. The normalized cell integral is invariant, so a
translation passes through the real pairing with its sign reversed.
-/

noncomputable section
namespace TorusSpace
open Filter

theorem translate_add (d : Point) (a b : R) :
    translate d (a + b) = translate d a + translate d b := rfl

theorem translate_sub (d : Point) (a b : R) :
    translate d (a - b) = translate d a - translate d b := rfl

theorem translate_smul (d : Point) (c : ℝ) (a : R) :
    translate d (c • a) = c • translate d a := rfl

theorem translate_mul (d : Point) (a b : R) :
    translate d (a * b) = translate d a * translate d b := rfl

theorem translate_translate (d e : Point) (a : R) :
    translate d (translate e a) = translate (d + e) a := by
  apply eval_ext
  intro x
  simp only [eval_translate, add_assoc]

theorem d_translate (d : Point) (f : R) (i : Fin 3) :
    chart.d i (translate d f) = translate d (chart.d i f) := by
  apply eval_ext
  intro x
  have h := hasDerivAt_axis i (translate d f) x 0
  simp only [zero_smul, add_zero, eval_translate, add_right_comm x _ d] at h
  simpa only [zero_smul, add_zero, eval_translate] using
    h.unique (hasDerivAt_axis i f (x + d) 0)

theorem partials_translate (d : Point) (f : R) (is : List (Fin 3)) :
    Contact.partials is (translate d f) = translate d (Contact.partials is f) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change chart.d i (Contact.partials is (translate d f)) =
      translate d (chart.d i (Contact.partials is f))
    rw [ih, d_translate]

theorem Variation.translate {F : ℝ → R} {f : R} (h : Variation F f) (d : Point) :
    Variation (fun t => TorusSpace.translate d (F t)) (TorusSpace.translate d f) := by
  intro x
  have hc : Continuous (fun y : ℝ × Point => (y.1, y.2 + d)) :=
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  refine ((h (x + d)).comp (x := (0, x)) hc.continuousAt).congr ?_
  filter_upwards with y
  by_cases e : y.1 = 0
  · simp only [Function.comp_apply, e, secant_zero, eval_translate]
  · simp only [Function.comp_apply, secant_eval _ _ _ e, eval_translate]

theorem JetVariation.translate {F : ℝ → R} {f : R} (h : JetVariation F f) (d : Point) :
    JetVariation (fun t => TorusSpace.translate d (F t)) (TorusSpace.translate d f) := by
  intro is
  simp only [partials_translate]
  exact (h is).translate d

private abbrev turnLength : ℝ := 2 * Real.pi

/-- The two integrals from zero to t cancel by periodicity. This uses
oriented intervals, so there is no restriction on the shift. -/
private theorem shift_integral (g : ℝ → ℝ) (hc : Continuous g)
    (hp : Function.Periodic g turnLength) (t : ℝ) :
    (∫ s in (0:ℝ)..turnLength, g (s+t)) = ∫ s in (0:ℝ)..turnLength, g s := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm turnLength t]
  have ht := intervalIntegral.integral_comp_add_right (a := 0) (b := t) g turnLength
  simp only [hp _, zero_add] at ht
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t (t + turnLength))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable 0 turnLength) (hc.intervalIntegrable turnLength (t + turnLength))
  linear_combination h₁ - h₂ - ht

private def sweep (i : Fin 3) (g : Point → ℝ) (x : Point) :=
  ∫ t in (0:ℝ)..turnLength, g (x + t • axis i)

private theorem sweep_continuous (i : Fin 3) {g : Point → ℝ} (hg : Continuous g) :
    Continuous (sweep i g) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hg.comp (continuous_fst.add (continuous_snd.smul continuous_const))

private theorem sweep_preserve (i : Fin 3) {g : Point → ℝ} {d : Point}
    (hp : Function.Periodic g d) : Function.Periodic (sweep i g) d := by
  intro x
  simp only [sweep, add_right_comm x d, hp _]

private theorem sweep_shift (i : Fin 3) {g : Point → ℝ} (hc : Continuous g)
    (hp : Function.Periodic g (turnLength • axis i)) (t : ℝ) :
    Function.Periodic (sweep i g) (t • axis i) := by
  intro x
  have p : Function.Periodic (fun s : ℝ => g (x + s • axis i)) turnLength := by
    intro s
    dsimp only
    rw [add_smul, ← add_assoc, hp]
  have e (s : ℝ) : x + t • axis i + s • axis i = x + (s + t) • axis i := by
    rw [add_assoc, ← add_smul, add_comm t s]
  simp only [sweep, e]
  exact shift_integral _ (hc.comp (continuous_const.add (continuous_id.smul continuous_const))) p t

private theorem avg_at (d : Point) (f : R) : avg (translate d f) =
    sweep 0 (sweep 1 (sweep 2 (fun x => eval x f))) d / turnLength ^ 3 := by
  have e (a b c : ℝ) : ![a,b,c] + d = d + a • axis 0 + b • axis 1 + c • axis 2 := by
    funext k
    fin_cases k <;> simp [axis, add_comm]
  rw [avg_apply]
  simp only [eval_translate, e, sweep, turnLength]

theorem avg_translate (d : Point) (f : R) : avg (translate d f) = avg f := by
  have hc := (smooth f).continuous
  have h₂ := sweep_preserve 0 (sweep_preserve 1 (sweep_shift 2 hc (periodic f 2) (d 2)))
  have h₁ := sweep_preserve 0 (sweep_shift 1 (sweep_continuous 2 hc)
    (sweep_preserve 2 (periodic f 1)) (d 1))
  have h₀ := sweep_shift 0 (sweep_continuous 1 (sweep_continuous 2 hc))
    (sweep_preserve 1 (sweep_preserve 2 (periodic f 0))) (d 0)
  have hz := avg_at 0 f
  rw [translate_zero] at hz
  have e : d = 0 + d 2 • axis 2 + d 1 • axis 1 + d 0 • axis 0 := by
    funext i
    fin_cases i <;> simp [axis]
  rw [avg_at, hz, e, h₀, h₁, h₂]

theorem avg_move (d : Point) (a b : R) :
    avg (a * translate d b) = avg (translate (-d) a * b) := by
  rw [← avg_translate (-d) (a * translate d b), translate_mul, translate_translate,
    neg_add_cancel, translate_zero]

#print axioms d_translate
#print axioms JetVariation.translate
#print axioms avg_translate
#print axioms avg_move

end TorusSpace

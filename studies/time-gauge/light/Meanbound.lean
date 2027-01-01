import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/- **Bounds for means.** `Atmost μ f c` says that the mean of the function `f` is at most `c`. It is written with the integral that cannot fail to exist, so it says nothing by accident if `f` has no mean. For a function that is not negative and has a mean it is the usual statement (`atmost_of_integral`, `Atmost.integral_le`). The rules here are those that the bound for matter along the course of the light needs: sums, products (`cs`), a change of the place that keeps the weight (`Atmost.comp`), and a mean over a stretch of time (`over_time`). `grow` says that a quantity changes at most by the sum of its rates over the time. -/
namespace Meanbound
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The mean of `f` is at most `c`.** Negative values of `f` count as zero. -/
def Atmost (μ : Measure Ω) (f : Ω → ℝ) (c : ℝ) : Prop := ∫⁻ z, ENNReal.ofReal (f z) ∂μ ≤ ENNReal.ofReal c

theorem Atmost.mono {f g : Ω → ℝ} {c : ℝ} (h : Atmost μ g c) (le : ∀ z, f z ≤ g z) : Atmost μ f c :=
  (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (le z)).trans h

theorem Atmost.weaken {f : Ω → ℝ} {c c' : ℝ} (h : Atmost μ f c) (le : c ≤ c') : Atmost μ f c' := h.trans (ENNReal.ofReal_le_ofReal le)

theorem Atmost.add {f g : Ω → ℝ} {a b : ℝ} (hf : Atmost μ f a) (hg : Atmost μ g b) (mf : Measurable f) (a0 : 0 ≤ a) (b0 : 0 ≤ b) : Atmost μ (fun z => f z + g z) (a + b) := by
  unfold Atmost
  calc ∫⁻ z, ENNReal.ofReal (f z + g z) ∂μ ≤ ∫⁻ z, (ENNReal.ofReal (f z) + ENNReal.ofReal (g z)) ∂μ := lintegral_mono fun z => ENNReal.ofReal_add_le
    _ = ∫⁻ z, ENNReal.ofReal (f z) ∂μ + ∫⁻ z, ENNReal.ofReal (g z) ∂μ := lintegral_add_left mf.ennreal_ofReal _
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal b := add_le_add hf hg
    _ = ENNReal.ofReal (a + b) := (ENNReal.ofReal_add a0 b0).symm

theorem Atmost.const_mul {f : Ω → ℝ} {a : ℝ} (hf : Atmost μ f a) {k : ℝ} (k0 : 0 ≤ k) : Atmost μ (fun z => k * f z) (k * a) := by
  unfold Atmost
  simp only [ENNReal.ofReal_mul k0]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left' hf _

/-- A change of the place that keeps the weight does not change a mean. -/
theorem Atmost.comp {f : Ω → ℝ} {c : ℝ} {φ : Ω → Ω} (hφ : MeasurePreserving φ μ μ) (mf : Measurable f) : Atmost μ (fun z => f (φ z)) c ↔ Atmost μ f c := by
  unfold Atmost
  rw [hφ.lintegral_comp mf.ennreal_ofReal]

/-- The usual statement gives `Atmost`. -/
theorem atmost_of_integral {f : Ω → ℝ} {c : ℝ} (int : Integrable f μ) (f0 : ∀ z, 0 ≤ f z) (le : ∫ z, f z ∂μ ≤ c) : Atmost μ f c := by
  unfold Atmost
  rw [← ofReal_integral_eq_lintegral_ofReal int (Filter.Eventually.of_forall f0)]
  exact ENNReal.ofReal_le_ofReal le

/-- `Atmost` gives the usual statement. -/
theorem Atmost.integral_le {f : Ω → ℝ} {c : ℝ} (h : Atmost μ f c) (mf : AEStronglyMeasurable f μ) (f0 : ∀ z, 0 ≤ f z) (c0 : 0 ≤ c) : Integrable f μ ∧ ∫ z, f z ∂μ ≤ c := by
  have nn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall f0
  refine ⟨⟨mf, (hasFiniteIntegral_iff_ofReal nn).mpr (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae nn mf]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal c0)

/-- **The mean of a product** is at most the root of the product of the means of the squares. -/
theorem cs {f g : Ω → ℝ} {P Q : ℝ} (mf : Measurable f) (mg : Measurable g) (f0 : ∀ z, 0 ≤ f z) (g0 : ∀ z, 0 ≤ g z) (hf : Atmost μ (fun z => f z ^ 2) P) (hg : Atmost μ (fun z => g z ^ 2) Q) : Atmost μ (fun z => f z * g z) (√P * √Q) := by
  unfold Atmost at *
  have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have sq : ∀ {k : Ω → ℝ}, (∀ z, 0 ≤ k z) → ∀ z, ENNReal.ofReal (k z) ^ (2 : ℝ) = ENNReal.ofReal (k z ^ 2) := fun k0 z => by
    rw [ENNReal.ofReal_rpow_of_nonneg (k0 z) zero_le_two, Real.rpow_two]
  have root : ∀ P : ℝ, ENNReal.ofReal P ^ (1 / 2 : ℝ) = ENNReal.ofReal √P := fun P => by
    rcases le_total 0 P with p | p
    · rw [ENNReal.ofReal_rpow_of_nonneg p half, Real.sqrt_eq_rpow]
    · rw [ENNReal.ofReal_of_nonpos p, Real.sqrt_eq_zero_of_nonpos p, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  calc ∫⁻ z, ENNReal.ofReal (f z * g z) ∂μ = ∫⁻ z, ((fun z => ENNReal.ofReal (f z)) * fun z => ENNReal.ofReal (g z)) z ∂μ := lintegral_congr fun z => ENNReal.ofReal_mul (f0 z)
    _ ≤ (∫⁻ z, ENNReal.ofReal (f z) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ z, ENNReal.ofReal (g z) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two mf.ennreal_ofReal.aemeasurable mg.ennreal_ofReal.aemeasurable
    _ ≤ ENNReal.ofReal P ^ (1 / 2 : ℝ) * ENNReal.ofReal Q ^ (1 / 2 : ℝ) := by
      simp only [sq f0, sq g0]
      exact mul_le_mul' (ENNReal.rpow_le_rpow hf half) (ENNReal.rpow_le_rpow hg half)
    _ = ENNReal.ofReal (√P * √Q) := by rw [root, root, ENNReal.ofReal_mul (Real.sqrt_nonneg P)]

/-- **A mean over a stretch of time.** If the mean of `b u` is at most `c` at each time `u` up to `T`, then the mean of the sum over this time is at most `T * c`. -/
theorem over_time [SFinite μ] {b : ℝ → Ω → ℝ} {G : Ω → ℝ} {c T : ℝ} (T0 : 0 ≤ T) (meas : Measurable fun p : ℝ × Ω => b p.1 p.2) (each : ∀ u ∈ Set.Icc 0 T, Atmost μ (b u) c) (le : ∀ z, ENNReal.ofReal (G z) ≤ ∫⁻ u in Set.Icc 0 T, ENNReal.ofReal (b u z)) : Atmost μ G (T * c) := by
  unfold Atmost
  have m : Measurable (Function.uncurry fun (z : Ω) (u : ℝ) => ENNReal.ofReal (b u z)) := (meas.comp measurable_swap).ennreal_ofReal
  calc ∫⁻ z, ENNReal.ofReal (G z) ∂μ ≤ ∫⁻ z, (∫⁻ u in Set.Icc 0 T, ENNReal.ofReal (b u z) ∂volume) ∂μ := lintegral_mono le
    _ = ∫⁻ u in Set.Icc 0 T, (∫⁻ z, ENNReal.ofReal (b u z) ∂μ) ∂volume := lintegral_lintegral_swap m.aemeasurable
    _ ≤ ∫⁻ _ in Set.Icc (0 : ℝ) T, ENNReal.ofReal c := setLIntegral_mono measurable_const fun u hu => each u hu
    _ = ENNReal.ofReal (T * c) := by rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm, ENNReal.ofReal_mul T0]

/-- **A quantity changes at most by the sum of its rates.** `G` has the rate `G' u` at each time, and the size of the rate is at most `b u`. -/
theorem grow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {G G' : ℝ → E} {b : ℝ → ℝ} {T : ℝ} (T0 : 0 ≤ T) (d : ∀ u, HasDerivAt G (G' u) u) (le : ∀ u, ‖G' u‖ ≤ b u) : ENNReal.ofReal ‖G T - G 0‖ ≤ ∫⁻ u in Set.Icc 0 T, ENNReal.ofReal (b u) := by
  by_cases fin : ∫⁻ u in Set.Icc 0 T, ENNReal.ofReal (b u) = ⊤
  · rw [fin]; exact le_top
  have e : G' = deriv G := funext fun u => (d u).deriv.symm
  have sm : StronglyMeasurable G' := e ▸ stronglyMeasurable_deriv G
  have bound : ∀ u, ‖G' u‖ₑ ≤ ENNReal.ofReal (b u) := fun u => by
    rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (le u)
  have int : IntegrableOn G' (Set.Icc 0 T) := ⟨sm.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun u => bound u) (lt_top_iff_ne_top.mpr fin)⟩
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => d u) ((intervalIntegrable_iff_integrableOn_Icc_of_le T0).mpr int)
  rw [← ftc, intervalIntegral.integral_of_le T0, ofReal_norm_eq_enorm]
  exact (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun u => bound u).trans (lintegral_mono_set Set.Ioc_subset_Icc_self))

#print axioms Atmost.mono
#print axioms Atmost.weaken
#print axioms Atmost.add
#print axioms Atmost.const_mul
#print axioms Atmost.comp
#print axioms atmost_of_integral
#print axioms Atmost.integral_le
#print axioms cs
#print axioms over_time
#print axioms grow
end Meanbound

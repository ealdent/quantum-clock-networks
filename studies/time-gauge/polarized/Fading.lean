import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/- **Sums over all classical states of finitely many modes.** A classical state is one complex number for each mode. The file proves the few integrals that the quantum theory of these modes needs: a function that falls off fast can be integrated, the integral of a derivative is zero, and the integral of a bell curve with a linear term is known. -/
namespace Fading
open MeasureTheory Filter Topology
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- The function that all others are compared with. -/
theorem fades : Integrable (fun z : ι → ℂ => Real.exp (-‖z‖)) := by
  have c : Continuous fun z : ι → ℂ => Real.exp (-‖z‖) := by fun_prop
  refine ⟨c.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => (Real.exp_pos _).le)]
  let d := Module.finrank ℝ (ι → ℂ)
  let B : ENNReal := volume (Metric.ball (0 : ι → ℂ) 1)
  have B1 : B ≠ ⊤ := measure_ball_lt_top.ne
  let A : ℕ → Set (ι → ℂ) := fun n => {z | (n : ℝ) ≤ ‖z‖ ∧ ‖z‖ < n + 1}
  have cover : (Set.univ : Set (ι → ℂ)) ⊆ ⋃ n, A n := fun z _ => Set.mem_iUnion.mpr ⟨⌊‖z‖⌋₊, Nat.floor_le (norm_nonneg z), Nat.lt_floor_add_one _⟩
  have part : ∀ n, ∫⁻ z in A n, ENNReal.ofReal (Real.exp (-‖z‖)) ≤ ENNReal.ofReal (Real.exp (-n) * (n + 1) ^ d) * B := fun n => by
    have m : volume (A n) ≤ ENNReal.ofReal ((n + 1 : ℝ) ^ d) * B := by
      refine (measure_mono (t := Metric.ball 0 (n + 1)) fun z hz => by simpa using hz.2).trans_eq ?_
      exact Measure.addHaar_ball_of_pos volume 0 (by positivity)
    calc _ ≤ ∫⁻ _ in A n, ENNReal.ofReal (Real.exp (-n)) := by
          refine setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hz.1))
      _ = ENNReal.ofReal (Real.exp (-n)) * volume (A n) := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (Real.exp (-n)) * (ENNReal.ofReal ((n + 1 : ℝ) ^ d) * B) := by gcongr
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have s : Summable fun n : ℕ => Real.exp (-n) * ((n : ℝ) + 1) ^ d := by
    have e1 : ‖Real.exp (-1)‖ < 1 := by rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; norm_num
    have h := summable_pow_mul_geometric_of_norm_lt_one d e1
    have h1 := ((summable_nat_add_iff 1).mpr h).mul_left (Real.exp 1)
    refine h1.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show Real.exp 1 * (((n : ℝ) + 1) ^ d * Real.exp ((n + 1) * -1)) = (Real.exp 1 * Real.exp ((n + 1) * -1)) * ((n : ℝ) + 1) ^ d by ring, ← Real.exp_add]
    congr 2
    ring
  calc _ = ∫⁻ z in Set.univ, ENNReal.ofReal (Real.exp (-‖z‖)) := by rw [Measure.restrict_univ]
    _ ≤ ∫⁻ z in ⋃ n, A n, ENNReal.ofReal (Real.exp (-‖z‖)) := lintegral_mono_set cover
    _ ≤ ∑' n, ∫⁻ z in A n, ENNReal.ofReal (Real.exp (-‖z‖)) := lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-n) * (n + 1) ^ d) * B := ENNReal.tsum_le_tsum part
    _ = (∑' n : ℕ, ENNReal.ofReal (Real.exp (-n) * (n + 1) ^ d)) * B := ENNReal.tsum_mul_right
    _ < ⊤ := ENNReal.mul_lt_top (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) s]; exact ENNReal.ofReal_lt_top) B1.lt_top

/-- A continuous function that falls off at least as fast can be integrated. -/
theorem fast {f : (ι → ℂ) → ℂ} (cf : Continuous f) {A : ℝ} (h : ∀ z, ‖f z‖ ≤ A * Real.exp (-‖z‖)) : Integrable f := (fades.const_mul A).mono' cf.aestronglyMeasurable (Eventually.of_forall h)

/-- **The integral of a derivative is zero.** Here `g'` is the derivative of `g` in the direction `u`. -/
theorem flat {g g' : (ι → ℂ) → ℂ} {u : ι → ℂ} (d : ∀ z, HasDerivAt (fun s : ℝ => g (z + (s : ℝ) • u)) (g' z) 0) (cg : Continuous g) {A : ℝ} (h : ∀ z, ‖g z‖ ≤ A * Real.exp (-‖z‖)) (h' : ∀ z, ‖g' z‖ ≤ A * Real.exp (-‖z‖)) : ∫ z, g' z = 0 := by
  have A0 : 0 ≤ A := by
    have a := (norm_nonneg _).trans (h 0)
    exact nonneg_of_mul_nonneg_left a (Real.exp_pos _)
  have ig := fast cg h
  let F : ℕ → (ι → ℂ) → ℂ := fun n z => ((n + 1 : ℝ) : ℂ) * (g (z + ((n : ℝ) + 1)⁻¹ • u) - g z)
  have zero : ∀ n, ∫ z, F n z = 0 := fun n => by
    rw [integral_const_mul, integral_sub (ig.comp_add_right _) ig, integral_add_right_eq_self, sub_self, mul_zero]
  have along : ∀ z (s : ℝ), HasDerivAt (fun s : ℝ => g (z + s • u)) (g' (z + s • u)) s := fun z s => by
    have a := (d (z + s • u))
    have b := HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℝ) s (h := fun t : ℝ => t - s) (h' := 1) (g₁ := fun t : ℝ => g (z + s • u + t • u)) (by simpa using a) ((hasDerivAt_id s).sub_const s)
    rw [one_smul] at b
    refine b.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show g (z + t • u) = g (z + s • u + (t - s) • u)
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have bound : ∀ n, ∀ᵐ z : ι → ℂ, ‖F n z‖ ≤ ‖(A * Real.exp ‖u‖) * Real.exp (-‖z‖)‖ := fun n => Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (by positivity)]
    have n0 : (0 : ℝ) < n + 1 := by positivity
    have t0 : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    have t1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    have m := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s : ℝ => g (z + s • u)) (f' := fun s => g' (z + s • u)) (C := (A * Real.exp ‖u‖) * Real.exp (-‖z‖)) (a := 0) (b := ((n : ℝ) + 1)⁻¹) (fun s _ => (along z s).hasDerivWithinAt) (fun s hs => by
      refine (h' _).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) A0
      have a := norm_sub_norm_le z (-(s • u))
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hs.1] at a
      have b : s * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (hs.2.le.trans t1) (norm_nonneg _)
      linarith) _ (Set.right_mem_Icc.mpr t0)
    simp only [zero_smul, add_zero, sub_zero] at m
    show ‖((n + 1 : ℝ) : ℂ) * _‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg n0.le]
    calc _ ≤ ((n : ℝ) + 1) * (A * Real.exp ‖u‖ * Real.exp (-‖z‖) * ((n : ℝ) + 1)⁻¹) := mul_le_mul_of_nonneg_left m n0.le
      _ = _ := by field_simp
  have lim : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (g' z)) := fun z => by
    have a := (hasDerivAt_iff_tendsto_slope.mp (d z)).comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by
      show (1 : ℝ) / (n + 1) ≠ 0
      positivity⟩)
    refine a.congr fun n => ?_
    show slope (fun s : ℝ => g (z + s • u)) 0 (1 / ((n : ℝ) + 1)) = _
    rw [slope_def_module]
    show _ = ((n + 1 : ℝ) : ℂ) * _
    rw [sub_zero, one_div, inv_inv, zero_smul, add_zero, Complex.real_smul]
  have t := tendsto_integral_of_dominated_convergence (fun z => ‖(A * Real.exp ‖u‖) * Real.exp (-‖z‖)‖) (fun n => (by fun_prop : Continuous (F n)).aestronglyMeasurable) (fades.const_mul _).norm bound (Eventually.of_forall lim)
  simp only [zero] at t
  exact tendsto_nhds_unique t tendsto_const_nhds |>.symm ▸ rfl

/-- The sum of all squares. -/
noncomputable def square (z : ι → ℂ) : ℝ := ∑ k, ‖z k‖ ^ 2

theorem square_nonneg (z : ι → ℂ) : 0 ≤ square z := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem square_one (z : ι → ℂ) (k : ι) : ‖z k‖ ^ 2 ≤ square z := Finset.single_le_sum (f := fun k => ‖z k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

theorem square_flows : Continuous (square (ι := ι)) := by unfold square; fun_prop

theorem square_conj (z : ι → ℂ) : (square z : ℂ) = ∑ k, z k * conj (z k) := by
  rw [square]
  push_cast
  exact Finset.sum_congr rfl fun k _ => (Complex.mul_conj' _).symm

theorem square_norm (z : ι → ℂ) : ‖z‖ ^ 2 ≤ square z := by
  have h : ‖z‖ ≤ √(square z) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun k => Real.le_sqrt_of_sq_le (square_one z k)
  calc ‖z‖ ^ 2 ≤ √(square z) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt (square_nonneg z)

/-- **The bell curve with a linear term.** -/
noncomputable def curve (p q z : ι → ℂ) : ℂ := Complex.exp (∑ k, (p k * z k + q k * conj (z k)) - square z)

theorem curve_flows (p q : ι → ℂ) : Continuous (curve p q) := by
  have := square_flows (ι := ι)
  unfold curve
  fun_prop

/-- A square in the exponent beats everything that is linear there. -/
theorem beats (S : ℝ) {x : ℝ} (x0 : 0 ≤ x) : (1 + x) ^ 2 * Real.exp (S * x - x ^ 2) ≤ Real.exp ((S + 3) ^ 2 / 4) * Real.exp (-x) := by
  rw [← Real.exp_add]
  have e : (1 + x) ^ 2 ≤ Real.exp x * Real.exp x := by
    have h := Real.add_one_le_exp x
    nlinarith
  calc _ ≤ (Real.exp x * Real.exp x) * Real.exp (S * x - x ^ 2) := mul_le_mul_of_nonneg_right e (Real.exp_pos _).le
    _ = Real.exp (x + x + (S * x - x ^ 2)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - (S + 3) / 2)])

/-- The size of the linear term. -/
noncomputable def pull (p q : ι → ℂ) : ℝ := ∑ k, (‖p k‖ + ‖q k‖)

theorem pull_nonneg (p q : ι → ℂ) : 0 ≤ pull p q := Finset.sum_nonneg fun _ _ => by positivity

theorem curve_size (p q z : ι → ℂ) : ‖curve p q z‖ ≤ Real.exp (pull p q * ‖z‖ - ‖z‖ ^ 2) := by
  rw [curve, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  rw [Complex.sub_re, Complex.ofReal_re]
  refine sub_le_sub ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)) (square_norm z)
  rw [pull, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj, add_mul]
  have := norm_le_pi_norm z k
  gcongr

theorem curve_fast (p q z : ι → ℂ) : (1 + ‖z‖) ^ 2 * ‖curve p q z‖ ≤ Real.exp ((pull p q + 3) ^ 2 / 4) * Real.exp (-‖z‖) :=
  (mul_le_mul_of_nonneg_left (curve_size p q z) (by positivity)).trans (beats _ (norm_nonneg _))

theorem grown (z : ι → ℂ) : 1 ≤ (1 + ‖z‖) ^ 2 ∧ 1 + ‖z‖ ≤ (1 + ‖z‖) ^ 2 := by
  have := norm_nonneg z
  constructor <;> nlinarith

/-- A continuous function that grows at most like a square can be integrated against the bell curve. -/
theorem curve_integrable (p q : ι → ℂ) {f : (ι → ℂ) → ℂ} (cf : Continuous f) {B : ℝ} (hf : ∀ z, ‖f z‖ ≤ B * (1 + ‖z‖) ^ 2) : Integrable (fun z => curve p q z * f z) := by
  refine fast ((curve_flows p q).mul cf) (A := B * Real.exp ((pull p q + 3) ^ 2 / 4)) fun z => ?_
  have B0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf 0)) (by positivity)
  rw [norm_mul]
  calc _ ≤ ‖curve p q z‖ * (B * (1 + ‖z‖) ^ 2) := mul_le_mul_of_nonneg_left (hf z) (norm_nonneg _)
    _ = B * ((1 + ‖z‖) ^ 2 * ‖curve p q z‖) := by ring
    _ ≤ B * (Real.exp ((pull p q + 3) ^ 2 / 4) * Real.exp (-‖z‖)) := mul_le_mul_of_nonneg_left (curve_fast p q z) B0
    _ = _ := by ring

/-- The derivative of the exponent in the direction `u`. -/
noncomputable def tilt (p q u z : ι → ℂ) : ℂ := ∑ k, (p k * u k + q k * conj (u k) - (z k * conj (u k) + u k * conj (z k)))

theorem curve_moves (p q u z : ι → ℂ) : HasDerivAt (fun s : ℝ => curve p q (z + s • u)) (curve p q z * tilt p q u z) 0 := by
  have l : ∀ k, HasDerivAt (fun s : ℝ => (z + s • u) k) (u k) 0 := fun k => by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (u k)).const_add (z k)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Complex.real_smul])
  have m : ∀ k, HasDerivAt (fun s : ℝ => conj ((z + s • u) k)) (conj (u k)) 0 := fun k => by
    have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := (z + (0 : ℝ) • u) k)).comp_hasDerivAt (0 : ℝ) (l k)
    exact h
  have e : ∀ x : ι → ℂ, curve p q x = Complex.exp (∑ k, (p k * x k + q k * conj (x k) - x k * conj (x k))) := fun x => by rw [curve, square_conj, Finset.sum_sub_distrib]
  simp only [e]
  have s := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (((l k).const_mul (p k)).fun_add ((m k).const_mul (q k))).fun_sub ((l k).fun_mul (m k))
  refine s.cexp.congr_deriv ?_
  simp only [tilt, zero_smul, add_zero]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem tilt_le (p q u z : ι → ℂ) : ‖tilt p q u z‖ ≤ (∑ k, (‖p k‖ + ‖q k‖ + 2) * ‖u k‖) * (1 + ‖z‖) := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have a := norm_le_pi_norm z k
  have b := norm_nonneg z
  have c : ‖p k * u k + q k * conj (u k) - (z k * conj (u k) + u k * conj (z k))‖ ≤ (‖p k‖ * ‖u k‖ + ‖q k‖ * ‖u k‖) + (‖z k‖ * ‖u k‖ + ‖u k‖ * ‖z k‖) := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq ?_) ((norm_add_le _ _).trans_eq ?_)) <;> simp only [norm_mul, RCLike.norm_conj]
  refine c.trans ?_
  have u0 := norm_nonneg (u k)
  have p0 := norm_nonneg (p k)
  have q0 := norm_nonneg (q k)
  nlinarith [mul_nonneg (mul_nonneg p0 u0) b, mul_nonneg (mul_nonneg q0 u0) b, mul_le_mul_of_nonneg_left a u0]

/-- The step along the real numbers and the one along the imaginary numbers of the mode `k`. -/
def step [DecidableEq ι] (k : ι) : ι → ℂ := Pi.single k 1

def side [DecidableEq ι] (k : ι) : ι → ℂ := Pi.single k Complex.I

/-- **One factor for a derivative.** Next to the bell curve the factor `z k - q k` does the same as half of the derivative `F₁ + i F₂` of the rest. -/
theorem traded [DecidableEq ι] (p q : ι → ℂ) (k : ι) {F F₁ F₂ : (ι → ℂ) → ℂ} (cF : Continuous F) (c₁ : Continuous F₁) (c₂ : Continuous F₂)
    (d₁ : ∀ z, HasDerivAt (fun s : ℝ => F (z + s • step k)) (F₁ z) 0) (d₂ : ∀ z, HasDerivAt (fun s : ℝ => F (z + s • side k)) (F₂ z) 0)
    {B : ℝ} (hF : ∀ z, ‖F z‖ ≤ B * (1 + ‖z‖)) (h₁ : ∀ z, ‖F₁ z‖ ≤ B) (h₂ : ∀ z, ‖F₂ z‖ ≤ B) :
    ∫ z, curve p q z * ((z k - q k) * F z) = ∫ z, curve p q z * ((F₁ z + Complex.I * F₂ z) / 2) := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (h₁ 0)
  have ct : ∀ u, Continuous (tilt p q u) := fun u => by unfold tilt; fun_prop
  -- both derivatives have the sum zero
  have one : ∀ (u : ι → ℂ) (F' : (ι → ℂ) → ℂ), Continuous F' → (∀ z, HasDerivAt (fun s : ℝ => F (z + s • u)) (F' z) 0) → (∀ z, ‖F' z‖ ≤ B) →
      Integrable (fun z => curve p q z * (tilt p q u z * F z)) ∧ Integrable (fun z => curve p q z * F' z) ∧ ∫ z, curve p q z * (tilt p q u z * F z) = -∫ z, curve p q z * F' z := fun u F' c' d' h' => by
    set S := ∑ k, (‖p k‖ + ‖q k‖ + 2) * ‖u k‖
    have S0 : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
    have b1 : ∀ z, ‖tilt p q u z * F z‖ ≤ (S * B) * (1 + ‖z‖) ^ 2 := fun z => by
      rw [norm_mul]
      calc _ ≤ (S * (1 + ‖z‖)) * (B * (1 + ‖z‖)) := mul_le_mul (tilt_le p q u z) (hF z) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have b2 : ∀ z, ‖F' z‖ ≤ B * (1 + ‖z‖) ^ 2 := fun z => (h' z).trans (le_mul_of_one_le_right B0 (grown z).1)
    have i1 := curve_integrable p q ((ct u).mul cF) b1
    have i2 := curve_integrable p q c' b2
    refine ⟨i1, i2, ?_⟩
    rw [eq_neg_iff_add_eq_zero, ← integral_add i1 i2]
    have fastly : ∀ {f : (ι → ℂ) → ℂ} {C : ℝ}, (∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ 2) → C ≤ S * B + B + B → ∀ z, ‖curve p q z * f z‖ ≤ (S * B + B + B) * Real.exp ((pull p q + 3) ^ 2 / 4) * Real.exp (-‖z‖) := fun {f C} hf hC z => by
      rw [norm_mul]
      calc _ ≤ ‖curve p q z‖ * ((S * B + B + B) * (1 + ‖z‖) ^ 2) := mul_le_mul_of_nonneg_left ((hf z).trans (mul_le_mul_of_nonneg_right hC (by positivity))) (norm_nonneg _)
        _ = (S * B + B + B) * ((1 + ‖z‖) ^ 2 * ‖curve p q z‖) := by ring
        _ ≤ (S * B + B + B) * (Real.exp ((pull p q + 3) ^ 2 / 4) * Real.exp (-‖z‖)) := mul_le_mul_of_nonneg_left (curve_fast p q z) (by positivity)
        _ = _ := by ring
    have SB : 0 ≤ S * B := mul_nonneg S0 B0
    refine flat (g := fun z => curve p q z * F z) (u := u) (fun z => ?_) ((curve_flows p q).mul cF) (fastly (C := B) (fun z => (hF z).trans (mul_le_mul_of_nonneg_left (grown z).2 B0)) (by linarith)) fun z => ?_
    · have m := (curve_moves p q u z).mul (d' z)
      refine m.congr_deriv ?_
      simp only [zero_smul, add_zero]
      ring
    · rw [← mul_add]
      refine fastly (f := fun z => tilt p q u z * F z + F' z) (C := S * B + B) (fun z => ?_) (by linarith) z
      refine (norm_add_le _ _).trans ((add_le_add (b1 z) (b2 z)).trans_eq (by ring))
  obtain ⟨i1, j1, e1⟩ := one _ F₁ c₁ d₁ h₁
  obtain ⟨i2, j2, e2⟩ := one _ F₂ c₂ d₂ h₂
  have t : ∀ z : ι → ℂ, tilt p q (step k) z + Complex.I * tilt p q (side k) z = 2 * (q k - z k) := fun z => by
    rw [tilt, tilt, Finset.sum_eq_single k (fun j _ n => by simp [step, Pi.single_eq_of_ne n]) (fun n => absurd (Finset.mem_univ k) n), Finset.sum_eq_single k (fun j _ n => by simp [side, Pi.single_eq_of_ne n]) (fun n => absurd (Finset.mem_univ k) n)]
    simp only [step, side, Pi.single_eq_same, map_one, Complex.conj_I]
    linear_combination (p k - q k + z k - conj (z k)) * Complex.I_sq
  have l : ∀ z, curve p q z * ((z k - q k) * F z) = -(1 / 2) * (curve p q z * (tilt p q (step k) z * F z)) + -(Complex.I / 2) * (curve p q z * (tilt p q (side k) z * F z)) := fun z => by
    linear_combination (1 / 2 * curve p q z * F z) * t z
  have r : ∀ z, curve p q z * ((F₁ z + Complex.I * F₂ z) / 2) = 1 / 2 * (curve p q z * F₁ z) + Complex.I / 2 * (curve p q z * F₂ z) := fun z => by ring
  simp only [l, r]
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_add (j1.const_mul _) (j2.const_mul _)]
  simp only [integral_const_mul]
  rw [e1, e2]
  ring

/-- The bell curve without a linear term has some sum. -/
noncomputable def mass (ι : Type*) [Fintype ι] : ℝ := ∫ z : ι → ℂ, Real.exp (-square z)

theorem curve_zero (z : ι → ℂ) : curve 0 0 z = (Real.exp (-square z) : ℂ) := by
  rw [curve]
  simp

theorem mass_is : ∫ z : ι → ℂ, curve 0 0 z = (mass ι : ℂ) := by
  simp only [curve_zero]
  exact integral_ofReal

theorem mass_pos : 0 < mass ι := by
  have i : Integrable (fun z : ι → ℂ => Real.exp (-square z)) := by
    have h := (curve_integrable (0 : ι → ℂ) 0 (f := fun _ => 1) continuous_const (B := 1) fun z => by rw [norm_one, one_mul]; exact (grown z).1).re
    refine h.congr (Eventually.of_forall fun z => ?_)
    show RCLike.re (curve 0 0 z * 1) = _
    rw [mul_one, curve_zero]
    exact Complex.ofReal_re _
  rw [mass, integral_pos_iff_support_of_nonneg (fun z => (Real.exp_pos _).le) i]
  have s : Function.support (fun z : ι → ℂ => Real.exp (-square z)) = Set.univ := Set.eq_univ_of_forall fun z => (Real.exp_pos _).ne'
  rw [s]
  exact isOpen_univ.measure_pos _ Set.univ_nonempty

/-- A term that is analytic does not change the sum. -/
theorem analytic (p : ι → ℂ) : ∫ z, curve p 0 z = (mass ι : ℂ) := by
  classical
  let w : (ι → ℂ) → ℂ := fun z => ∑ k, p k * z k
  have cw : Continuous w := by fun_prop
  -- each moment is zero
  have none' : ∀ t : ℝ, ∫ z, curve ((t : ℂ) • p) 0 z * w z = 0 := fun t => by
    have k0 : ∀ k, ∫ z, curve ((t : ℂ) • p) 0 z * ((z k - (0 : ι → ℂ) k) * 1) = 0 := fun k => by
      have h := traded ((t : ℂ) • p) 0 k (F := fun _ => 1) (F₁ := fun _ => 0) (F₂ := fun _ => 0) continuous_const continuous_const continuous_const (fun z => hasDerivAt_const _ _) (fun z => hasDerivAt_const _ _) (B := 1) (fun z => by rw [norm_one, one_mul]; linarith [norm_nonneg z]) (fun z => by simp) (fun z => by simp)
      rw [h]
      simp
    have i : ∀ k, Integrable fun z : ι → ℂ => curve ((t : ℂ) • p) 0 z * (p k * z k) := fun k => curve_integrable _ _ (by fun_prop) (B := ‖p k‖) fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm z k).trans ((by linarith : ‖z‖ ≤ 1 + ‖z‖).trans (grown z).2)) (norm_nonneg _)
    have e : ∀ z, curve ((t : ℂ) • p) 0 z * w z = ∑ k, curve ((t : ℂ) • p) 0 z * (p k * z k) := fun z => Finset.mul_sum _ _ _
    simp only [e]
    rw [integral_finset_sum _ fun k _ => i k]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h := k0 k
    simp only [Pi.zero_apply, sub_zero, mul_one] at h
    calc _ = ∫ z, p k * (curve ((t : ℂ) • p) 0 z * z k) := integral_congr_ae (Eventually.of_forall fun z => by ring)
      _ = _ := by rw [integral_const_mul, h, mul_zero]
  have split : ∀ (t : ℝ) z, curve ((t : ℂ) • p) 0 z = Complex.exp (t * w z) * curve 0 0 z := fun t z => by
    rw [curve, curve, ← Complex.exp_add]
    congr 1
    simp only [w, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, add_zero, Finset.sum_const_zero, zero_sub, mul_assoc]
    ring
  have grows : ∀ z, curve p 0 z - curve 0 0 z = ∫ t in (0 : ℝ)..1, curve ((t : ℂ) • p) 0 z * w z := fun z => by
    have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => curve ((t : ℂ) • p) 0 z) (curve ((t : ℂ) • p) 0 z * w z) t := fun t => by
      simp only [split]
      have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w z)).cexp.mul_const (curve 0 0 z)
      refine h.congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
      ring
    have c : Continuous fun t : ℝ => curve ((t : ℂ) • p) 0 z * w z := by simp only [split]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (c.intervalIntegrable _ _)]
    simp
  have joint : Continuous fun x : ℝ × (ι → ℂ) => curve ((x.1 : ℂ) • p) 0 x.2 * w x.2 := by
    have := curve_flows (0 : ι → ℂ) 0
    simp only [split]
    fun_prop
  have i₁ := curve_integrable p 0 (f := fun _ => 1) continuous_const (B := 1) fun z => by rw [norm_one, one_mul]; exact (grown z).1
  have i₀ := curve_integrable (0 : ι → ℂ) 0 (f := fun _ => 1) continuous_const (B := 1) fun z => by rw [norm_one, one_mul]; exact (grown z).1
  simp only [mul_one] at i₁ i₀
  rw [← sub_eq_zero, ← mass_is, ← integral_sub i₁ i₀]
  simp only [grows, intervalIntegral.integral_of_le zero_le_one]
  rw [integral_integral_swap]
  · simp only [none', integral_zero]
  · let S := pull p 0
    let W := ∑ k, ‖p k‖
    have W0 : 0 ≤ W := Finset.sum_nonneg fun k _ => norm_nonneg _
    have b : Integrable (fun x : (ι → ℂ) × ℝ => (W * Real.exp ((S + 3) ^ 2 / 4) * Real.exp (-‖x.1‖)) * 1) (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := Integrable.mul_prod (fades.const_mul _) (integrable_const (1 : ℝ))
    refine b.mono' ((joint.comp continuous_swap).aestronglyMeasurable) ?_
    have m : ∀ᵐ x : (ι → ℂ) × ℝ ∂(volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))), x.2 ∈ Set.Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [m] with x hx
    show ‖curve ((x.2 : ℂ) • p) 0 x.1 * w x.1‖ ≤ _
    have w1 : ‖w x.1‖ ≤ W * (1 + ‖x.1‖) ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x.1 k).trans ((by linarith : ‖x.1‖ ≤ 1 + ‖x.1‖).trans (grown x.1).2)) (norm_nonneg _)
    have s1 : pull ((x.2 : ℂ) • p) 0 ≤ S := Finset.sum_le_sum fun k _ => by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      have := mul_le_mul_of_nonneg_right hx.2 (norm_nonneg (p k))
      linarith
    have s0 := pull_nonneg ((x.2 : ℂ) • p) 0
    rw [norm_mul, mul_one]
    calc _ ≤ ‖curve ((x.2 : ℂ) • p) 0 x.1‖ * (W * (1 + ‖x.1‖) ^ 2) := mul_le_mul_of_nonneg_left w1 (norm_nonneg _)
      _ = W * ((1 + ‖x.1‖) ^ 2 * ‖curve ((x.2 : ℂ) • p) 0 x.1‖) := by ring
      _ ≤ W * (Real.exp ((pull ((x.2 : ℂ) • p) 0 + 3) ^ 2 / 4) * Real.exp (-‖x.1‖)) := mul_le_mul_of_nonneg_left (curve_fast _ _ _) W0
      _ ≤ W * (Real.exp ((S + 3) ^ 2 / 4) * Real.exp (-‖x.1‖)) := by gcongr
      _ = _ := by ring

/-- **The sum of a bell curve with a linear term.** -/
theorem curve_sum (p q : ι → ℂ) : ∫ z, curve p q z = Complex.exp (∑ k, p k * q k) * (mass ι : ℂ) := by
  have e : ∀ z, curve p q (z + q) = Complex.exp (∑ k, p k * q k) * curve (fun k => p k - conj (q k)) 0 z := fun z => by
    rw [curve, curve, ← Complex.exp_add]
    congr 1
    rw [square_conj, square_conj, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.add_apply, map_add, Pi.zero_apply]
    ring
  rw [← integral_add_right_eq_self _ q]
  simp only [e]
  rw [integral_const_mul, analytic]

#print axioms fades
#print axioms fast
#print axioms flat
#print axioms square_nonneg
#print axioms square_one
#print axioms square_flows
#print axioms square_conj
#print axioms square_norm
#print axioms curve_flows
#print axioms beats
#print axioms pull_nonneg
#print axioms curve_size
#print axioms curve_fast
#print axioms grown
#print axioms curve_integrable
#print axioms curve_moves
#print axioms tilt_le
#print axioms traded
#print axioms curve_zero
#print axioms mass_is
#print axioms mass_pos
#print axioms analytic
#print axioms curve_sum
end Fading

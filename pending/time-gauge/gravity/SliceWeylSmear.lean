import SliceWeylSmearWindow

/-! # Compact smoothing by iterating the zero-mass scalar propagator -/
noncomputable section
namespace ADM.Slice.Tidal.Smear
open WaveSharp MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1400000
variable {δ : ℝ}

variable {a : ℤ → ℂ} {t : ℝ}

theorem window_summable (ha : Summable a) (t : ℝ) (j : ℕ) :
    Summable (fun n => a n * (window t n : ℂ)^j) := by
  refine Summable.of_norm_bounded ha.norm fun n => ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (window_le _ _))

/-- Applying a normalized massless propagator enlarges the half-chord support by at most t/2. -/
theorem window_support (ha : Summable a)
    (hz : ∀ x : ℝ, δ < |Real.sin (x/2)| → ∑' n : ℤ, a n * phase (n*x) = 0)
    (ht : 0 < t) (x : ℝ) (hx : δ + t/2 < |Real.sin (x/2)|) :
    ∑' n : ℤ, (a n * (window t n : ℂ)) * phase (n*x) = 0 := by
  have e := Scalar.causal_line ha hz (le_refl (0:ℝ))
    (show δ + |t|/2 < |Real.sin (x/2)| by rwa [abs_of_pos ht])
  have g := e.mul_right (t:ℂ)⁻¹
  rw [zero_mul] at g
  apply HasSum.tsum_eq
  refine g.congr_fun fun n => ?_
  have hc : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [Scalar.sincTime_eq,lineFreq,zero_add,Real.sqrt_sq_eq_abs,Complex.ofReal_mul,window]
  field_simp

theorem window_power_support (ha : Summable a)
    (hz : ∀ x : ℝ, δ < |Real.sin (x/2)| → ∑' n : ℤ, a n * phase (n*x) = 0)
    (ht : 0 < t) (j : ℕ) (x : ℝ) (hx : δ + j*t/2 < |Real.sin (x/2)|) :
    ∑' n : ℤ, (a n * (window t n : ℂ)^j) * phase (n*x) = 0 := by
  induction j generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_div,add_zero] at hx
    simpa only [pow_zero,mul_one] using hz x hx
  | succ j ih =>
    have hh : (δ + (j:ℝ)*t/2) + t/2 < |Real.sin (x/2)| := by
      rw [Nat.cast_succ] at hx
      linarith
    simpa only [pow_succ,← mul_assoc] using
      window_support (window_summable ha t j) ih ht x hh

/-- The initial box autocorrelation uses half the support budget. Four further
normalized wave propagators give an absolutely summable fourth moment. -/
def coefficient (δ : ℝ) (n : ℤ) : ℝ :=
  weight (δ/2) n * window (δ/4) n ^ 4

theorem coefficient_nonneg (δ : ℝ) (n : ℤ) : 0 ≤ coefficient δ n :=
  mul_nonneg (weight_pos _ _) (by positivity)

theorem coefficient_summable (hd : 0 < δ) (hu : δ ≤ 1) : Summable (coefficient δ) := by
  have h := (weight_sum (show 0 < δ/2 by positivity) (by linarith)).summable
  apply Complex.summable_ofReal.mp
  simpa only [coefficient,Complex.ofReal_mul,Complex.ofReal_pow] using
    window_summable (Complex.summable_ofReal.mpr h) (δ/4) 4

theorem coefficient_fourth (hd : 0 < δ) (hu : δ ≤ 1) :
    Summable (fun n : ℤ => |(n:ℝ)| ^ 4 * coefficient δ n) := by
  have h := (weight_sum (show 0 < δ/2 by positivity) (by linarith)).summable
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (coefficient_nonneg _ _)) (fun n => ?_)
    (h.mul_right (((δ/4)⁻¹)^4))
  have hd' : 0 < δ/4 := by positivity
  calc
    _ = weight (δ/2) n * (|(n:ℝ)| * |window (δ/4) n|)^4 := by
      rw [coefficient,mul_pow,show |window (δ/4) n| ^ 4 = window (δ/4) n ^ 4 by
        rw [← abs_pow,abs_of_nonneg (by positivity)]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (window_decay hd' n) 4)
      (weight_pos _ _)

theorem coefficient_vanish (hd : 0 < δ) (hu : δ ≤ 1) (x : ℝ) (hx : δ < |Real.sin (x/2)|) :
    ∑' n : ℤ, (coefficient δ n:ℂ) * phase (n*x) = 0 := by
  have h := (weight_sum (show 0 < δ/2 by positivity) (by linarith)).summable
  have hz (y : ℝ) (hy : δ/2 < |Real.sin (y/2)|) :
      ∑' n : ℤ, (weight (δ/2) n:ℂ) * phase (n*y) = 0 :=
    (tsum_congr fun n : ℤ => mul_comm (weight (δ/2) n : ℂ) (phase (n*y))).trans
      (corr_zero hy).tsum_eq
  have he := window_power_support (Complex.summable_ofReal.mpr h) hz
    (show 0 < δ/4 by positivity) 4 x (by norm_num;linarith)
  simpa only [coefficient,Complex.ofReal_mul,Complex.ofReal_pow] using he

def profile (hd : 0 < δ) (hu : δ ≤ 1) : Profile δ where
  a := coefficient δ
  nonneg := coefficient_nonneg δ
  zero := by simp [coefficient,weight_zero (show 0 < δ/2 by positivity) (by linarith),window]
  one := mul_pos (weight_first (by positivity) (by linarith))
    (pow_pos (window_one (by positivity) (by linarith)) _)
  even n := by simp [coefficient,weight_neg,window]
  summable := coefficient_summable hd hu
  fourth := coefficient_fourth hd hu
  vanish := coefficient_vanish hd hu

theorem exists_smear (hd : 0 < δ) (hu : δ ≤ 1) : Nonempty (Profile δ) := ⟨profile hd hu⟩

#print axioms window_power_support
#print axioms coefficient_fourth
#print axioms coefficient_vanish
#print axioms profile
#print axioms exists_smear
end ADM.Slice.Tidal.Smear

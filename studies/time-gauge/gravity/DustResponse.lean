import DustChoice

/-!
# The return probability of the cyclic seed

For the Lebesgue completion the measured response depends on the
width of the interval. Translating the whole band changes absolute
energy but has no effect on this binary probability.
-/

noncomputable section
namespace DustEnergy.Band
open MeasureTheory Filter Relational
open scoped InnerProductSpace

variable (a b : ℝ) (hab : a < b) (hb : b < 0)

def response (a b : ℝ) (hab : a < b) (hb : b < 0) (t : ℝ) : ℝ :=
  let L := lebesgue a b hab hb
  L.probability L.seed (L.evolve t L.seed)

theorem response_zero : response a b hab hb 0 = 1 := by
  let L := lebesgue a b hab hb
  change L.probability L.seed (L.evolve 0 L.seed) = _
  rw [L.evolve_zero, ContinuousLinearMap.one_apply, probability, project_born,
    ray_same L.seed_ne]

theorem response_integral (t : ℝ) :
    response a b hab hb t = ‖bandIntegral a b t‖ ^ 2 / (b - a) ^ 2 := by
  let L := lebesgue a b hab hb
  have m : ‖L.seed‖ ^ 2 = b - a := by
    rw [L.seed_norm_sq, lebesgue_total, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have e : ⟪L.seed, L.evolve t L.seed⟫_ℂ = bandIntegral a b t := seed_lebesgue a b hab hb t
  change L.probability L.seed (L.evolve t L.seed) = _
  rw [probability, project_born, ray_swap, ray, L.evolve_norm, e, ← pow_two, m]

private theorem endpoint_norm (t : ℝ) :
    ‖Complex.exp ((-Complex.I * (t : ℂ)) * (b : ℂ)) -
      Complex.exp ((-Complex.I * (t : ℂ)) * (a : ℂ))‖ =
      ‖Complex.exp (-Complex.I * ((t * (b-a) : ℝ) : ℂ)) - 1‖ := by
  let c := -Complex.I * (t : ℂ)
  have n : ‖Complex.exp (c * (a : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp [c]
  have e : Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ)) =
      (Complex.exp (-Complex.I * ((t * (b-a) : ℝ) : ℂ)) - 1) * Complex.exp (c * (a : ℂ)) := by
    rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_sub]
    congr 2
    unfold c
    ring
  rw [e, norm_mul, n, mul_one]

/-- A normalized expression depending only on the dimensionless product
    of duration and spectral width. -/
theorem response_formula (t : ℝ) (ht : t ≠ 0) :
    response a b hab hb t =
      ‖Complex.exp (-Complex.I * ((t * (b-a) : ℝ) : ℂ)) - 1‖ ^ 2 / (t * (b-a)) ^ 2 := by
  rw [response_integral, bandIntegral_formula _ _ _ ht, norm_div, endpoint_norm, norm_mul,
    norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, div_pow,
    sq_abs, div_div, mul_pow]

theorem response_eq_zero_iff (t : ℝ) (ht : t ≠ 0) :
    response a b hab hb t = 0 ↔ ∃ n : ℤ, t * (b-a) = n * (2 * Real.pi) := by
  have w : t * (b-a) ≠ 0 := mul_ne_zero ht (sub_ne_zero.mpr hab.ne')
  rw [response_formula _ _ _ _ _ ht, div_eq_zero_iff, or_iff_left (pow_ne_zero _ w),
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, ← Complex.exp_zero,
    Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n,hn⟩
    have h := congrArg Complex.im hn
    simp at h
    refine ⟨-n, ?_⟩
    push_cast
    linarith
  · rintro ⟨n,hn⟩
    refine ⟨-n, ?_⟩
    rw [hn]
    push_cast
    ring

theorem orthogonal_reading :
    response a b hab hb (2 * Real.pi / (b-a)) = 0 := by
  have w : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [response_eq_zero_iff _ _ _ _ _ (div_ne_zero (by positivity) w)]
  exact ⟨1, by rw [div_mul_cancel₀ _ w, Int.cast_one, one_mul]⟩

theorem same_response (c d : ℝ) (hcd : c < d) (hd : d < 0) (t s : ℝ)
    (e : t * (b-a) = s * (d-c)) :
    response a b hab hb t = response c d hcd hd s := by
  by_cases ht : t = 0
  · rw [ht, zero_mul] at e
    have hs := (mul_eq_zero.mp e.symm).resolve_right (sub_ne_zero.mpr hcd.ne')
    rw [ht, hs, response_zero, response_zero]
  have hs : s ≠ 0 := by
    intro h
    rw [h, zero_mul] at e
    exact mul_ne_zero ht (sub_ne_zero.mpr hab.ne') e
  rw [response_formula _ _ _ _ _ ht, response_formula _ _ _ _ _ hs, e]

theorem probability_relative (B : Band) (s t : ℝ) :
    B.probability (B.evolve s B.seed) (B.evolve t B.seed) =
      B.probability B.seed (B.evolve (t-s) B.seed) := by
  simp only [probability, project_born]
  rw [ray_swap, ray_swap _ B.seed, ray, ray, B.evolve_turn,
    B.evolve_norm, B.evolve_norm, B.evolve_norm,
    ← ContinuousLinearMap.mul_apply, ← B.evolve_add, show -s+t=t-s by ring]

/-- Identical seed transition data need not determine the absolute energy.
    These two constant waves are normalized and give identical probabilities
    for every pair of times. No linear isometry intertwines their Hamiltonians. -/
theorem same_data_different_energy :
    ∃ B C : Band, B.Decays ∧ C.Decays ∧ ‖B.seed‖ ^ 2 = 1 ∧ ‖C.seed‖ ^ 2 = 1 ∧
      (∀ s t, B.probability (B.evolve s B.seed) (B.evolve t B.seed) =
        C.probability (C.evolve s C.seed) (C.evolve t C.seed)) ∧
      ¬ ∃ j : B.Space →ₗᵢ[ℂ] C.Space, ∀ f, j (B.energy f) = C.energy (j f) := by
  let L := lebesgue (-4) (-3) (by norm_num) (by norm_num)
  let R := lebesgue (-2) (-1) (by norm_num) (by norm_num)
  refine ⟨L,R,lebesgue_decays _ _ _ _,lebesgue_decays _ _ _ _,?_,?_,?_,
    L.disjoint_no_intertwiner R (show (-3:ℝ) < -2 by norm_num)⟩
  · rw [L.seed_norm_sq, lebesgue_total]
    norm_num
  · rw [R.seed_norm_sq, lebesgue_total]
    norm_num
  · intro s t
    rw [L.probability_relative, R.probability_relative]
    exact same_response (-4) (-3) (by norm_num) (by norm_num)
      (-2) (-1) (by norm_num) (by norm_num) (t-s) (t-s) (by ring)

#print axioms response_zero
#print axioms response_integral
#print axioms response_formula
#print axioms response_eq_zero_iff
#print axioms orthogonal_reading
#print axioms same_response
#print axioms probability_relative
#print axioms same_data_different_energy
end DustEnergy.Band

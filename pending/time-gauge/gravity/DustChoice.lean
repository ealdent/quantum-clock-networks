import DustFading

/-!
# Inequivalent choices of the energy measure

Even with both constant waves normalized to norm one, different
choices can produce inequivalent dynamics. The algebraic cyclic
sequence alone does not select the physical inner product.
-/
noncomputable section
namespace DustEnergy.Band
open MeasureTheory Set
open scoped InnerProductSpace

variable (B : Band)

theorem seed_norm_sq : ‖B.seed‖ ^ 2 = (B.μ univ).toReal := by
  have e : ⟪B.seed, B.seed⟫_ℂ = ((B.μ univ).toReal : ℂ) := by
    have h := B.seed_integral 0
    simpa [B.evolve_zero, MeasureTheory.integral_const, Measure.real, Complex.real_smul] using h
  have w := congrArg Complex.re e
  rw [Complex.ofReal_re] at w
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) B.seed).symm.trans w

/-- A comparison of first moments on just one nonzero state rules
    out an energy-preserving isometry between disjoint ordered bands. -/
theorem disjoint_no_intertwiner (C : Band) (h : B.hi < C.lo) :
    ¬ ∃ j : B.Space →ₗᵢ[ℂ] C.Space, ∀ f, j (B.energy f) = C.energy (j f) := by
  rintro ⟨j,hj⟩
  have left := (B.energy_bounds B.seed).2
  have right := (C.energy_bounds (j B.seed)).1
  rw [← hj, j.inner_map_map, j.norm_map] at right
  exact (mul_lt_mul_of_pos_right h (sq_pos_of_pos (norm_pos_iff.mpr B.seed_ne))).not_ge
    (right.trans left)

theorem disjoint_alternative :
    ∃ C : Band, C.Decays ∧
      ¬ ∃ j : B.Space →ₗᵢ[ℂ] C.Space, ∀ f, j (B.energy f) = C.energy (j f) := by
  have h := B.negative
  exact ⟨lebesgue (B.hi/2) (B.hi/4) (by linarith) (by linarith),
    lebesgue_decays _ _ _ _, B.disjoint_no_intertwiner _ (show B.hi < B.hi/2 by linarith)⟩

/-- Equal masses and the same norm of the cyclic seed still leave
    inequivalent, decaying completions. -/
theorem inequivalent_normalized :
    ∃ B C : Band, B.Decays ∧ C.Decays ∧ ‖B.seed‖ ^ 2 = 1 ∧ ‖C.seed‖ ^ 2 = 1 ∧
      ¬ ∃ j : B.Space →ₗᵢ[ℂ] C.Space, ∀ f, j (B.energy f) = C.energy (j f) := by
  let L := lebesgue (-4) (-3) (by norm_num) (by norm_num)
  let R := lebesgue (-2) (-1) (by norm_num) (by norm_num)
  refine ⟨L,R,lebesgue_decays _ _ _ _,lebesgue_decays _ _ _ _,?_,?_,
    L.disjoint_no_intertwiner R (show (-3:ℝ) < -2 by norm_num)⟩
  · rw [L.seed_norm_sq, lebesgue_total]
    norm_num
  · rw [R.seed_norm_sq, lebesgue_total]
    norm_num

#print axioms seed_norm_sq
#print axioms disjoint_no_intertwiner
#print axioms disjoint_alternative
#print axioms inequivalent_normalized
end DustEnergy.Band

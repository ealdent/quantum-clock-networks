import SchwarzschildClock
import RelationalTransition

/-!
# What a boundary observer must be able to measure

A projection onto a superposition of masses distinguishes any two
different end-clock differences if the first state can be prepared.
Mass-only observables give constant probabilities on every solution.
-/

noncomputable section
namespace Schwarzschild.Clock
open MeasureTheory Filter Relational
open scoped InnerProductSpace Topology ComplexConjugate

/-- Any fixed value of the relative phase occurs on at most countably
    many log masses and hence on a null set. -/
theorem thin {s : ℝ} (ns : s ≠ 0) (z : ℂ) : ∀ᵐ x ∂dx, amplitude s x ≠ z := by
  by_cases nz : z = 0
  · exact Eventually.of_forall fun x => by rw [nz]; exact Complex.exp_ne_zero _
  let p (n : ℤ) := Real.log ((-(Complex.log z).im - n * (2 * Real.pi)) / s)
  have h : {x | amplitude s x = z} ⊆ Set.range p := by
    intro x hx
    have e : Complex.exp (-Complex.I * ((s * Real.exp x : ℝ) : ℂ)) =
        Complex.exp (Complex.log z) := by rw [Complex.exp_log nz]; exact hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
    have q := congrArg Complex.im hn
    simp [-Complex.ofReal_exp] at q
    refine ⟨n, ?_⟩
    unfold p
    rw [show (-(Complex.log z).im - n * (2 * Real.pi)) / s = Real.exp x by
      rw [div_eq_iff ns]; linarith, Real.log_exp]
  rw [ae_iff]
  simpa using ((Set.countable_range p).mono h).measure_zero dx

theorem vector_ne {y : H} (n : y ≠ 0) (s : ℝ) : W s y ≠ 0 :=
  fun h => n ((W s).injective (by rw [h, map_zero]))

/-- No normalizable physical ray is periodic. -/
theorem separate {y : H} (n : y ≠ 0) {s t : ℝ} (ne : s ≠ t) :
    ¬ ∃ z : ℂ, W s y = z • W t y := by
  rintro ⟨z, h⟩
  have r : W (s - t) y = z • y := by
    rw [show s - t = -t + s by ring, dynamics.add, h, map_smul, dynamics.forth]
  apply n
  apply Lp.ext
  filter_upwards [W_ae (s - t) y, Lp.coeFn_smul z y, thin (sub_ne_zero.mpr ne) z,
    Lp.coeFn_zero ℂ 2 dx] with x a b c d
  rw [r, b, Pi.smul_apply, smul_eq_mul] at a
  rw [d]
  exact (mul_eq_mul_right_iff.mp a).resolve_left (Ne.symm c)

/-- Set a binary test by choosing one nonzero wave packet. Its value on
    an arbitrary physical state is the normalized squared projection. -/
def yes (test y : H) := ‖project test y‖ ^ 2 / ‖y‖ ^ 2

theorem probability (test y : H) : 0 ≤ yes test y ∧ yes test y ≤ 1 := by
  rw [yes, project_born]
  exact ray_range _ _

/-- A single fixed mass-mixing test has probability one at the reference
    reading and strictly less at every different reading. -/
theorem strict {y : H} (n : y ≠ 0) {s t : ℝ} (ne : s ≠ t) :
    yes (W s y) (W s y) = 1 ∧ yes (W s y) (W t y) < 1 := by
  simp only [yes, project_born]
  exact ⟨ray_same (vector_ne n s), ray_lt (vector_ne n t) (vector_ne n s) (separate n ne.symm)⟩

/-- In the description with fixed solution data the same experiment
    is an ordinary rank-one projection conjugated by the clock unitary. -/
theorem heisenberg (test y : H) (s : ℝ) :
    W (-s) (project test (W s y)) = project (W (-s) test) y := by
  rw [project_at, project_at, map_smul, dynamics.turn, neg_neg, LinearIsometry.norm_map]

theorem on_solution {Ψ : History} (h : Physical Ψ) (n : data h ≠ 0)
    {u v u' v' : ℝ} (ne : u - v ≠ u' - v') :
    ∃ test : H, yes test (W (u - v) (data h)) = 1 ∧ yes test (W (u' - v') (data h)) < 1 :=
  ⟨W (u - v) (data h), strict n ne⟩

/-- A bounded operator that acts by a function of positive mass.
    This is a restriction on the allowed algebra. -/
def MassOnly (A : H →L[ℂ] H) : Prop :=
  ∃ f : ℝ → ℂ, ∀ y : H, ⇑(A y) =ᵐ[dx] fun x => f (Real.exp x) * y x

def Commutes (A : H →L[ℂ] H) := ∀ s y, A (W s y) = W s (A y)

theorem mass_commutes {A : H →L[ℂ] H} (h : MassOnly A) : Commutes A := by
  obtain ⟨f, hf⟩ := h
  intro s y
  apply Lp.ext
  filter_upwards [hf (W s y), W_ae s y, W_ae s (A y), hf y] with x a b c d
  rw [a, b, c, d, mul_left_comm]

/-- If mass is superselected, both expectations and yes/no statistics are
    frozen. This implication only needs commutation with the unitary group. -/
theorem frozen {A : H →L[ℂ] H} (h : Commutes A) (y : H) (s : ℝ) :
    ⟪W s y, A (W s y)⟫_ℂ = ⟪y, A y⟫_ℂ ∧
    ‖A (W s y)‖ ^ 2 / ‖W s y‖ ^ 2 = ‖A y‖ ^ 2 / ‖y‖ ^ 2 := by
  rw [h, LinearIsometry.inner_map_map, LinearIsometry.norm_map, LinearIsometry.norm_map]
  exact ⟨rfl, rfl⟩

/-- The distinguishing test explicitly violates the restriction. -/
theorem mixing {y : H} (n : y ≠ 0) : ¬MassOnly (project y) := by
  intro h
  have e : yes y (W 1 y) = yes y y := (frozen (mass_commutes h) y 1).2
  have a := strict n zero_ne_one
  rw [dynamics.none, e, a.1] at a
  exact lt_irrefl _ a.2

#print axioms separate
#print axioms strict
#print axioms heisenberg
#print axioms on_solution
#print axioms mass_commutes
#print axioms frozen
#print axioms mixing
end Schwarzschild.Clock

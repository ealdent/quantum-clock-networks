import DustBounds
import DustEvolution
import RelationalTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Distinct readings for every nonzero wave

At any two different times the relative phase takes each fixed value
on only countably many energies. A finite atomless measure therefore
gives exact projective separation even without absolute continuity.
-/
noncomputable section
namespace DustEnergy.Band
open MeasureTheory Filter Set Relational
open scoped InnerProductSpace

variable (B : Band)

theorem phase_thin {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    ∀ᵐ x ∂B.μ, B.phase t x ≠ z := by
  by_cases hz : z = 0
  · exact Eventually.of_forall fun x => by rw [hz, B.phase_apply]; exact Complex.exp_ne_zero _
  let p (n : ℤ) := (-(Complex.log z).im - n * (2 * Real.pi)) / t
  have h : {x | B.phase t x = z} ⊆ Subtype.val ⁻¹' range p := by
    intro x hx
    change B.phase t x = z at hx
    rw [B.phase_apply] at hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hx.trans (Complex.exp_log hz).symm)
    have q := congrArg Complex.im hn
    simp at q
    refine ⟨n, ?_⟩
    unfold p
    rw [div_eq_iff ht]
    linarith
  rw [ae_iff]
  simpa only [ne_eq, not_not] using
    (((Set.countable_range p).preimage Subtype.val_injective).mono h).measure_zero B.μ

theorem evolve_ne_zero {f : B.Space} (hf : f ≠ 0) (t : ℝ) : B.evolve t f ≠ 0 :=
  norm_ne_zero_iff.mp ((B.evolve_norm t f).symm ▸ norm_ne_zero_iff.mpr hf)

theorem separate {f : B.Space} (hf : f ≠ 0) {s t : ℝ} (hst : s ≠ t) :
    ¬ ∃ z : ℂ, B.evolve s f = z • B.evolve t f := by
  rintro ⟨z,h⟩
  have e : B.evolve (s-t) f = z • f := by
    rw [show s-t = -t+s by ring, B.evolve_add, ContinuousLinearMap.mul_apply, h, map_smul,
      ← ContinuousLinearMap.mul_apply, ← B.evolve_add, neg_add_cancel, B.evolve_zero,
      ContinuousLinearMap.one_apply]
  rw [B.evolve_eq_multiply] at e
  exact hf (B.null_level (B.multiply_ae _ f) (B.phase_thin (sub_ne_zero.mpr hst) z) e)

/-- A projection measurement onto the state prepared at the reference time. -/
def probability (test f : B.Space) : ℝ := ‖project test f‖ ^ 2 / ‖f‖ ^ 2

theorem probability_bounds (test f : B.Space) :
    0 ≤ B.probability test f ∧ B.probability test f ≤ 1 := by
  rw [probability, project_born]
  exact ray_range _ _

theorem distinct_readings {f : B.Space} (hf : f ≠ 0) {s t : ℝ} (hst : s ≠ t) :
    B.probability (B.evolve s f) (B.evolve s f) = 1 ∧
    B.probability (B.evolve s f) (B.evolve t f) < 1 := by
  simp only [probability, project_born]
  exact ⟨ray_same (B.evolve_ne_zero hf s),
    ray_lt (B.evolve_ne_zero hf t) (B.evolve_ne_zero hf s) (B.separate hf hst.symm)⟩

#print axioms phase_thin
#print axioms evolve_ne_zero
#print axioms separate
#print axioms probability_bounds
#print axioms distinct_readings
end DustEnergy.Band

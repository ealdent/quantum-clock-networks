import GowdyVolumeSubtractRelative
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Projective separation for every nonzero clock packet

Every level set of a nonconstant reciprocal phase is countable.
Consequently a scalar subtraction with nonzero action changes every
nonzero state by a positive distance even after fitting a common scalar.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp VolumeFlow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Weyl (phase)

/-- No fixed coefficient can equal the reciprocal phase on a set of
positive Lebesgue measure. -/
theorem reciprocal_thin {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    ∀ᵐ k : ℝ ∂volume, phase (t/k) ≠ z := by
  by_cases hz : z = 0
  · exact Eventually.of_forall fun k => by rw [hz,phase]; exact Complex.exp_ne_zero _
  let p (n : ℤ) := t / ((Complex.log z).im + n * (2*Real.pi))
  have h : {k | phase (t/k) = z} ⊆ range p := by
    intro k hk
    change phase (t/k) = z at hk
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hk.trans (Complex.exp_log hz).symm)
    have he := congrArg Complex.im hn
    simp at he
    refine ⟨n,?_⟩
    unfold p
    rw [← he]
    by_cases h₀ : k = 0
    · simp [h₀]
    field_simp
  rw [ae_iff]
  simpa only [ne_eq,not_not] using ((countable_range p).mono h).measure_zero volume

theorem run_separates {t : ℝ} (ht : t ≠ 0) {x : Kin E} (hx : x ≠ 0) (z : ℂ) :
    run t x ≠ z • x := by
  intro h
  have he := run_ae t x
  rw [h] at he
  apply hx
  apply Lp.ext
  filter_upwards [he,Lp.coeFn_smul z x,reciprocal_thin (neg_ne_zero.mpr ht) z,
    Lp.coeFn_zero E 2 (volume : Measure ℝ)] with k hi hv hp hz
  rw [hv,Pi.smul_apply] at hi
  rw [hz,Pi.zero_apply]
  exact Classical.byContradiction fun hn => hp (smul_left_injective ℂ hn hi.symm)

omit [CompleteSpace E] in
private theorem orthogonal_gap {x y : E} (hx : x ≠ 0) (hn : ∀ z : ℂ, y ≠ z • x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, ε ≤ ‖y - z • x‖ := by
  let a := ⟪x,y⟫_ℂ / ⟪x,x⟫_ℂ
  let w := y - a • x
  have hw : ⟪x,w⟫_ℂ = 0 := by
    rw [show w = y - a • x from rfl,inner_sub_right,inner_smul_right]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (inner_self_ne_zero.mpr hx)).symm
  refine ⟨‖w‖,norm_pos_iff.mpr (sub_ne_zero.mpr (hn a)),fun z => ?_⟩
  have hp : ⟪(a-z) • x,w⟫_ℂ = 0 := by rw [inner_smul_left,hw,mul_zero]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [show y - z • x = (a-z) • x + w by unfold w; rw [sub_smul]; abel,
    sq,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hp]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

theorem run_gap {t : ℝ} (ht : t ≠ 0) {x : Kin E} (hx : x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, ε ≤ ‖run t x - z • x‖ :=
  orthogonal_gap hx (run_separates ht hx)

variable {A : Model E} (d : Cut A)

theorem Cut.phase_gap {a b : ℝ} (ht : d.action a b ≠ 0) {x : Kin E} (hx : x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, ε ≤ ‖(history d.model).U a b x - z • (history A).U a b x‖ := by
  rw [d.history_eq]
  exact run_gap (neg_ne_zero.mpr ht) (by rw [← norm_ne_zero_iff,LinearIsometryEquiv.norm_map,norm_ne_zero_iff]; exact hx)

#print axioms reciprocal_thin
#print axioms run_separates
#print axioms run_gap
#print axioms Cut.phase_gap

end ADM.Gowdy.VolumeSubtract

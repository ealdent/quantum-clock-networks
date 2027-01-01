import GowdyVolumeUVMeanLift
import GowdyArealWindowBase
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Passing local commutation through momentum-dependent approximations

All representatives are fixed only up to null sets. Countability gives a
common set of full measure before the approximating sequence is chosen
in each fibre. The choice itself need not be measurable. -/

noncomputable section
namespace ADM.Gowdy.VolumeUVDirect
open MeasureTheory Filter
open History (Kin)
open Product (Op)
open ArealWindow (event event_norm_sq)
open scoped Topology
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 180000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Commutation with every momentum event makes the operator norm bound
valid at almost every momentum for each fixed input. -/
theorem local_bound (T : Kin E →L[ℂ] Kin E)
    (he : ∀ (S : Set ℝ) (hS : MeasurableSet S) X, T (event hS X) = event hS (T X))
    (X : Kin E) : ∀ᵐ k : ℝ, ‖T X k‖ ≤ ‖T‖ * ‖X k‖ := by
  have hi (Y : Kin E) : Integrable (fun k => ‖Y k‖^2) (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp Y).1).mp (Lp.memLp Y)
  have h : (fun k : ℝ => ‖T X k‖^2) ≤ᵐ[volume] (fun k => ‖T‖^2 * ‖X k‖^2) := by
    refine ae_le_of_forall_setIntegral_le (hi (T X)) ((hi X).const_mul _) ?_
    intro S hS _
    rw [integral_const_mul, ← event_norm_sq hS, ← event_norm_sq hS, ← he,
      ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  filter_upwards [h] with k hk
  rw [← mul_pow] at hk
  exact (sq_le_sq₀ (norm_nonneg (T X k)) (mul_nonneg (norm_nonneg T) (norm_nonneg (X k)))).mp hk

/-- It suffices to approximate the target unitary strongly in almost every
fibre by a sequence from one countable family of tests that commute with `T`. -/
theorem glue_ae {ι : Type} [Countable ι] (T : Kin E →L[ℂ] Kin E)
    (he : ∀ (S : Set ℝ) (hS : MeasurableSet S) X, T (event hS X) = event hS (T X))
    (W : ι → Op (Kin E)) (w : ι → ℝ → Op E)
    (hw : ∀ i X, ∀ᵐ k : ℝ, W i X k = w i k (X k))
    (hc : ∀ i X, T (W i X) = W i (T X)) (V : Op E)
    (ha : ∀ᵐ k : ℝ, ∃ u : ℕ → ι, ∀ x : E,
      Tendsto (fun n => w (u n) k x) atTop (𝓝 (V x)))
    (X : Kin E) : T (constLift V X) = constLift V (T X) := by
  have hi (i : ι) : ∀ᵐ k : ℝ,
      ‖T (constLift V X) k - w i k (T X k)‖ ≤ ‖T‖ * ‖V (X k) - w i k (X k)‖ := by
    have hb := local_bound T he (constLift V X - W i X)
    rw [map_sub, hc] at hb
    filter_upwards [hb, Lp.coeFn_sub (T (constLift V X)) (W i (T X)),
      Lp.coeFn_sub (constLift V X) (W i X), hw i (T X), hw i X, constLift_ae V X]
      with k hk h₁ h₂ h₃ h₄ h₅
    rwa [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃, h₄, h₅] at hk
  apply Lp.ext
  filter_upwards [ha, ae_all_iff.mpr hi, constLift_ae V (T X)] with k hk hki hV
  obtain ⟨u, hu⟩ := hk
  have hl := ((tendsto_const_nhds (x := T (constLift V X) k)).sub (hu (T X k))).norm
  have hr := (tendsto_const_nhds (x := ‖T‖)).mul
    (((tendsto_const_nhds (x := V (X k))).sub (hu (X k))).norm)
  have h := le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun n => hki (u n))
  rw [sub_self, norm_zero, mul_zero] at h
  rw [hV]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem glue {ι : Type} [Countable ι] (T : Kin E →L[ℂ] Kin E)
    (he : ∀ (S : Set ℝ) (hS : MeasurableSet S) X, T (event hS X) = event hS (T X))
    (W : ι → Op (Kin E)) (w : ι → ℝ → Op E)
    (hw : ∀ i X, ∀ᵐ k : ℝ, W i X k = w i k (X k))
    (hc : ∀ i X, T (W i X) = W i (T X)) (V : Op E)
    (ha : ∀ k : ℝ, k ≠ 0 → ∃ u : ℕ → ι, ∀ x : E,
      Tendsto (fun n => w (u n) k x) atTop (𝓝 (V x)))
    (X : Kin E) : T (constLift V X) = constLift V (T X) := by
  have hn : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  exact glue_ae T he W w hw hc V (hn.mono ha) X

#print axioms local_bound
#print axioms glue_ae
#print axioms glue

end ADM.Gowdy.VolumeUVDirect

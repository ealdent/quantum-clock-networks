import GowdyVolumeUVFixed

/-! # Gluing strongly continuous families from a common countable dense set -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


open VolumeUVDirect (constLift constLift_ae)
open History (Kin)
open MeasureTheory Set
open Product (site)
variable {U : ℝ → ℝ → Op State} {S : Set ℝ} {T : State →L[ℂ] State}

variable {G : ℝ → ℝ}

open ArealWindow (event)
open VolumeUVDirect (local_bound)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem glue_dense {ι : Type} [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι] [Nonempty ι] (T : Kin E →L[ℂ] Kin E)
    (he : ∀ (S : Set ℝ) (hS : MeasurableSet S) X, T (event hS X) = event hS (T X))
    (W : ι → Op (Kin E)) (w : ι → ℝ → Op E)
    (hw : ∀ i X, ∀ᵐ k : ℝ, W i X k = w i k (X k))
    (hc : ∀ i X, T (W i X) = W i (T X)) (V : Op E)
    (hcont : ∀ k x, Continuous (fun i => w i k x))
    (ha : ∀ k : ℝ, k ≠ 0 → ∃ u : ℕ → ι, ∀ x : E,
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
  have hn : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn, ae_all_iff.mpr (fun n => hi (TopologicalSpace.denseSeq ι n)),
    constLift_ae V (T X)] with k hk hkd hV
  have hki (i : ι) :
      ‖T (constLift V X) k - w i k (T X k)‖ ≤ ‖T‖ * ‖V (X k) - w i k (X k)‖ := by
    refine (TopologicalSpace.denseRange_denseSeq ι).induction_on i ?_ hkd
    exact isClosed_le (continuous_const.sub (hcont k (T X k))).norm
      (continuous_const.mul (continuous_const.sub (hcont k (X k))).norm)
  obtain ⟨u, hu⟩ := ha k hk
  have hl := ((tendsto_const_nhds (x := T (constLift V X) k)).sub (hu (T X k))).norm
  have hr := (tendsto_const_nhds (x := ‖T‖)).mul
    (((tendsto_const_nhds (x := V (X k))).sub (hu (X k))).norm)
  have h := le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun n => hki (u n))
  rw [sub_self, norm_zero, mul_zero] at h
  rw [hV]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem site_limit (n : ℕ) {V : ℕ → Op Oscillator} {W : Op Oscillator}
    (hv : ∀ x, Tendsto (fun j => V j x) atTop (𝓝 (W x))) (y : Radiation) :
    Tendsto (fun j => site ground n (V j) y) atTop (𝓝 (site ground n W y)) := by
  refine Product.tendsto_of_ket ground (fun j => site ground n (V j)) (site ground n W) ?_ y
  intro f
  simp only [VolumeUVProduct.site_entry]
  exact ((Product.slot f n).continuous.tendsto _).comp (hv (f.val n))

#print axioms glue_dense
#print axioms site_limit

end ADM.Gowdy.VolumeUV.Rigidity

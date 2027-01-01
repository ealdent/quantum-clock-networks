import GowdyVolumeGraphRefine
import GowdyVolumeGraphSigned

/-! # The full unsubtracted generator on bounded signed scales
The sign of k controls the diverging direction. The lower estimate on
the norm is uniform on 0 < |k| ≤ K, including arbitrarily small scales.
It concerns the generator, with no assertion about limits of its exponentials.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open VolumeRotor Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 3000

variable {ι : Type*} {l : Filter ι} {N m : ι → ℕ} {δ hbar b : ι → ℝ}

variable [∀ i, NeZero (N i)] [∀ i, NeZero (m i)] (η : ι → ℝ)
local notation "A" => fun i => lattice (N i) (m i) (δ i) (η i) (hbar i)

theorem Refines.signed_lower (h : Refines l N m δ hbar b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ k : ℝ, k ≠ 0 → ∀ x : fixed (A i),
      ((N i:ℝ)^2*c/2 - 5*k^2/4) * ‖x‖^2 ≤
        k * (⟪x,full (physical (A i)) k (b i) x⟫_ℂ).re := by
  obtain ⟨c,hc,he⟩ := h.lower η
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with i hi
  intro k hk x
  exact le_trans (by linarith only [hi x]) (physical_full_lower (A i) hk (b i) x)

theorem Refines.signed_uniform (h : Refines l N m δ hbar b) (K D : ℝ) :
    ∀ᶠ i in l, ∀ k : ℝ, k ≠ 0 → |k| ≤ K → ∀ x : fixed (A i),
      D * ‖x‖^2 ≤ k * (⟪x,full (physical (A i)) k (b i) x⟫_ℂ).re := by
  filter_upwards [h.uniform η (2*D + 5*K^2/2)] with i hi
  intro k hk hK x
  have he := pow_le_pow_left₀ (abs_nonneg _) hK 2
  rw [sq_abs] at he
  refine le_trans ?_ (physical_full_lower (A i) hk (b i) x)
  linarith only [hi x,mul_le_mul_of_nonneg_right he (sq_nonneg ‖x‖)]

theorem Refines.full_uniform (h : Refines l N m δ hbar b) {K : ℝ} (hK : 0 < K) (D : ℝ) :
    ∀ᶠ i in l, ∀ k : ℝ, k ≠ 0 → |k| ≤ K → ∀ x : fixed (A i),
      D * ‖x‖ ≤ ‖full (physical (A i)) k (b i) x‖ := by
  filter_upwards [h.signed_uniform η K (K*D)] with i hi
  intro k hk he x
  exact norm_of_signed_bound (D := D) hK he x (full (physical (A i)) k (b i) x) (hi k hk he x)

/-- Bounded spectral shifts cannot remove this divergence. -/
theorem Refines.residual (h : Refines l N m δ hbar b) {K : ℝ} (hK : 0 < K) (Z D : ℝ) :
    ∀ᶠ i in l, ∀ k : ℝ, k ≠ 0 → |k| ≤ K → ∀ z : ℂ, ‖z‖ ≤ Z → ∀ x : fixed (A i),
      D * ‖x‖ ≤ ‖full (physical (A i)) k (b i) x - z • x‖ := by
  filter_upwards [h.full_uniform η hK (D+Z)] with i hi
  intro k hk he z hz x
  have ha := norm_sub_norm_le (full (physical (A i)) k (b i) x) (z • x)
  rw [norm_smul] at ha
  linarith only [hi k hk he x,ha,mul_le_mul_of_nonneg_right hz (norm_nonneg x)]

theorem Refines.full_diverges (h : Refines l N m δ hbar b) {K : ℝ} (hK : 0 < K)
    {k : ι → ℝ} (hk : ∀ᶠ i in l, k i ≠ 0 ∧ |k i| ≤ K) (x : ∀ i, fixed (A i))
    (hx : ∀ᶠ i in l, ‖x i‖ = 1) :
    Tendsto (fun i => ‖full (physical (A i)) (k i) (b i) (x i)‖) l atTop := by
  refine tendsto_atTop.mpr fun D => ?_
  filter_upwards [h.full_uniform η hK D,hk,hx] with i hi hg hh
  simpa only [hh,mul_one] using hi (k i) hg.1 hg.2 (x i)

#print axioms Refines.signed_lower
#print axioms Refines.signed_uniform
#print axioms Refines.full_uniform
#print axioms Refines.residual
#print axioms Refines.full_diverges

end ADM.Gowdy.VolumeGraph

import GowdyVolumeForceFinite

/-! # Uniform gradient energy under refinement

Only the first-field span, its step and the quantum parameter enter.
The proof works if the number of spatial sites is eventually at least
two. It needs no lower bound on the observed log area and imposes
no restriction on the second-field mesh.
-/
noncomputable section
namespace ADM.Gowdy.VolumeForce
open VolumeRotor (lattice Space)
open VolumeGraph (fixed meshGap Refines)
open VolumeMoving (T V physicalT physicalV)
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3400
set_option maxRecDepth 3300

variable {ι : Type*} {l : Filter ι} {N m : ι → ℕ} {δ hbar b : ι → ℝ}
variable [∀ i, NeZero (N i)] [∀ i, NeZero (m i)] (η : ι → ℝ)
local notation "A" => fun i => lattice (N i) (m i) (δ i) (η i) (hbar i)

theorem uniform {w u D : ℝ} (hw : 0 < w) (hu : 0 < u) (hD : 0 < D)
    (hs : ∀ᶠ i in l, 2 ≤ N i) (hd : Tendsto δ l (𝓝 0))
    (hspan : ∀ᶠ i in l, w ≤ (m i:ℝ) * δ i) (hq : ∀ᶠ i in l, u ≤ |hbar i|) :
    ∀ᶠ i in l, ∀ x : fixed (A i),
      (⟪x,physicalT (A i) x⟫_ℂ).re ≤ D * (N i:ℝ)^2 * ‖x‖^2 →
      coefficient w u D * (N i:ℝ)^2 * ‖x‖^2 ≤ (⟪x,physicalV (A i) x⟫_ℂ).re := by
  filter_upwards [hs,hspan,hq,hd.eventually_lt_const (radius_pos hw hu hD)]
    with i hi hiw hiu hir
  have hp : 0 < δ i := pos_of_mul_pos_right (hw.trans_le hiw) (Nat.cast_nonneg _)
  exact physical_finite (δ i) (η i) (hbar i) hw hu hD hiu hi hp hir.le hiw

theorem lower (h : Refines l N m δ hbar b) {D : ℝ} (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ x : fixed (A i), ‖x‖ = 1 →
      (⟪x,physicalT (A i) x⟫_ℂ).re ≤ D * (N i:ℝ)^2 →
      c * (N i:ℝ)^2 ≤ (⟪x,physicalV (A i) x⟫_ℂ).re := by
  obtain ⟨w,hw,hspan⟩ := h.span
  obtain ⟨u,hu,hq⟩ := h.quantum
  refine ⟨coefficient w u D,coefficient_pos hw hu hD,?_⟩
  filter_upwards [uniform η hw hu hD (h.sites.eventually (eventually_ge_atTop 2))
    h.mesh hspan hq] with i hi x hx
  simpa only [hx,one_pow,mul_one] using hi x

theorem acceleration (h : Refines l N m δ hbar b) {D : ℝ} (hD : 0 < D) (s : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ∀ (r : ℝ), s ≤ r → ∀ x : fixed (A i), ‖x‖ = 1 →
      (⟪x,physicalT (A i) x⟫_ℂ).re ≤ D * (N i:ℝ)^2 →
      c * (N i:ℝ)^2 ≤ VolumeAccel.mean (VolumeAccel.numerator (VolumeMoving.physical (A i)) r) x := by
  obtain ⟨c,hc,he⟩ := lower η h hD
  refine ⟨2 * Real.exp (2*s) * c,by positivity,?_⟩
  filter_upwards [he] with i hi r hr x hx ht
  rw [(VolumeMoving.physicalSplit (A i)).numerator_mean,mul_assoc (2 * _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr (by norm_num))) (by norm_num))
    (hi x hx ht) (by positivity) (by positivity)


#print axioms uniform
#print axioms lower
#print axioms acceleration
end ADM.Gowdy.VolumeForce

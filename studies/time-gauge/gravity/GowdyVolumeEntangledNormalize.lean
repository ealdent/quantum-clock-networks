import GowdyVolumeEntangledTrack

/-! # Normalization of a superposition -/

noncomputable section
namespace ADM.Gowdy.VolumeEntangled
open Filter Set MeasureTheory History VolumeProp VolumeChannel
open ArealFourier (tensor tensor_norm tensor_inner fourier)
open VolumeRotor (separation separation_le le_separation Product tensor_product)
open Weyl (phase W)
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem hom_bound (X : Kin E) {z : ℂ} (hz : z ≠ 0) :
    separation (z • X) ≤ ‖z‖ * separation X := by
  rw [← div_le_iff₀' (norm_pos_iff.mpr hz)]
  apply le_separation
  intro Y hY
  rw [div_le_iff₀' (norm_pos_iff.mpr hz), ← norm_smul, smul_sub]
  exact separation_le _ (hY.smul (z := fun _ => z) (Lp.coeFn_smul _ _))

theorem separation_smul (X : Kin E) (z : ℂ) :
    separation (z • X) = ‖z‖ * separation X := by
  by_cases hz : z = 0
  · rw [hz, zero_smul, norm_zero, zero_mul]
    have hp : Product (0 : Kin E) := by
      have h : Product ((0:ℂ) • tensor (0:Weyl.H) (0:E)) :=
        (tensor_product _ _).smul (z := fun _ => 0) (Lp.coeFn_smul _ _)
      simpa only [zero_smul] using h
    exact le_antisymm (by simpa using separation_le 0 hp) Metric.infDist_nonneg
  refine (hom_bound X hz).antisymm ?_
  have h := hom_bound (z • X) (inv_ne_zero hz)
  rw [inv_smul_smul₀ hz, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.mpr hz)] at h
  exact h

def unitPart (x : E) := ((‖x‖:ℂ)⁻¹) • x

theorem unitPart_norm {x : E} (hx : 0 < ‖x‖) : ‖unitPart x‖ = 1 := by
  rw [unitPart, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le,
    inv_mul_cancel₀ hx.ne']

theorem unitPart_separation [CompleteSpace E] (A : Model E) (x : E) (s t : ℝ) (f : Weyl.H) :
    separation (evolved A (unitPart x) s t f) = separation (evolved A x s t f) / ‖x‖ := by
  have ht (z : ℂ) : tensor f (z • x) = z • tensor f x := by
    simpa only [zero_smul, add_zero] using tensor_linear f x x z 0
  unfold unitPart evolved
  rw [ht, map_smul, map_smul, separation_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_eq_inv_mul]

section Sequence
variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
  {A : ∀ n, Model (E n)} {v w : ∀ n, E n} {s t d e : ℕ → ℝ} {f : Weyl.H}

omit [∀ n, CompleteSpace (E n)] in
theorem sum_norm_limit (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
    (hvw : Tendsto (fun n => ⟪v n,w n⟫_ℂ) atTop (𝓝 0)) (α β : ℂ) :
    Tendsto (fun n => ‖α • v n + β • w n‖) atTop (𝓝 (Real.sqrt (‖α‖^2 + ‖β‖^2))) := by
  have hi : Tendsto (fun n => RCLike.re ⟪α • v n, β • w n⟫_ℂ) atTop (𝓝 0) := by
    simp only [inner_smul_left, inner_smul_right]
    have hh := Complex.continuous_re.continuousAt.tendsto.comp
      ((hvw.const_mul (conj α)).const_mul β)
    simpa only [Function.comp_def, mul_zero, Complex.zero_re] using hh
  have ht : Tendsto (fun n => ‖α • v n + β • w n‖^2) atTop (𝓝 (‖α‖^2 + ‖β‖^2)) := by
    simp only [norm_add_sq (𝕜 := ℂ), norm_smul, hv, hw, mul_one]
    simpa only [mul_zero, add_zero] using
      ((hi.const_mul 2).const_add (‖α‖^2)).add_const (‖β‖^2)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using ht.sqrt

variable (hv : ∀ n, ‖v n‖ = 1) (hw : ∀ n, ‖w n‖ = 1)
  (hd : Tracks A v s t d) (he : Tracks A w s t e)
include hv hw hd he

theorem normalized_limit (hf : ‖f‖ = 1)
    (hfg : ∀ n, ⟪W 0 (d n) f, W 0 (e n) f⟫_ℂ = 0)
    {α β : ℂ} (hα : α ≠ 0) :
    (∀ᶠ n in atTop, ‖unitPart (α • v n + β • w n)‖ = 1) ∧
    Tendsto (fun n => separation (evolved (A n) (unitPart (α • v n + β • w n)) (s n) (t n) f))
      atTop (𝓝 (min ‖α‖ ‖β‖ / Real.sqrt (‖α‖^2 + ‖β‖^2))) := by
  have hu := sum_norm_limit hv hw (automatic_orthogonality hv hw hd he hf hfg) α β
  have hp : 0 < Real.sqrt (‖α‖^2 + ‖β‖^2) := by positivity
  refine ⟨(hu.eventually_const_lt hp).mono fun _ h => unitPart_norm h, ?_⟩
  simp only [unitPart_separation]
  exact (evolved_limit hv hw hd he hf hfg α β).div hu hp.ne'

end Sequence

#print axioms separation_smul
#print axioms unitPart
#print axioms unitPart_norm
#print axioms unitPart_separation
#print axioms sum_norm_limit
#print axioms normalized_limit

end ADM.Gowdy.VolumeEntangled

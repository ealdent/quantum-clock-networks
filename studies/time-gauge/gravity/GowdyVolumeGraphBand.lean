import GowdyVolumeGraphSigned
import GowdyArealWindowBase

/-! # Localizing the signed Hamiltonian on its direct-integral graph

The graph records an L² image under the full fibre Hamiltonian.
The choice of a value at zero signed scale is immaterial. A positive
first absolute moment bound suffices to retain a fixed fraction of
the mass in a compact interval of scales.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ArealWindow

/-- The exact domain relation for the unsubtracted fibrewise generator. -/
def FullGraph (B : Model E) (b : ℝ) (X Y : Kin E) : Prop :=
  ∀ᵐ k : ℝ ∂volume, full B k b (X k) = Y k

/-- Projection onto the signed scales with magnitude at most K. -/
def band (K : ℝ) : Kin E →L[ℂ] Kin E :=
  event (measurableSet_Icc (a := -K) (b := K))

omit [CompleteSpace E] in
theorem band_ae (K : ℝ) (X : Kin E) :
    ⇑(band K X) =ᵐ[volume] (Icc (-K) K).indicator ⇑X :=
  event_ae measurableSet_Icc X

omit [CompleteSpace E] in
theorem band_mono {K L : ℝ} (h : K ≤ L) (X : Kin E) :
    ‖band K X‖ ≤ ‖band L X‖ :=
  event_mono measurableSet_Icc measurableSet_Icc (Icc_subset_Icc (neg_le_neg h) h) X

variable {B : Model E} {b : ℝ} {X Y : Kin E}

theorem FullGraph.band_lower (h : FullGraph B b X Y) {K D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ k : ℝ, k ≠ 0 → |k| ≤ K → ∀ x : E, D * ‖x‖ ≤ ‖full B k b x‖) :
    D * ‖band K X‖ ≤ ‖Y‖ := by
  rw [← Real.norm_of_nonneg hD, ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  have h₀ : ∀ᵐ k : ℝ ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [h₀,h,Lp.coeFn_smul D (band K X),band_ae K X] with k hk hy hv he
  rw [hv,Pi.smul_apply,he,norm_smul,Real.norm_of_nonneg hD]
  by_cases hi : k ∈ Icc (-K) K
  · rw [indicator_of_mem hi,← hy]
    exact hd k hk (abs_le.mpr hi) (X k)
  rw [indicator_of_notMem hi,norm_zero,mul_zero]
  exact norm_nonneg _

theorem FullGraph.band_scale (h : FullGraph B b X Y) {K D : ℝ} (hK : 0 < K)
    (hD : 0 < D) (hsmall : 5*K^2 ≤ D)
    (hd : ∀ k : ℝ, k ≠ 0 → ∀ x : E, (D/2 - 5*k^2/4) * ‖x‖^2 ≤
      k * (⟪x,full B k b x⟫_ℂ).re) :
    D * ‖band K X‖ ≤ 4*K * ‖Y‖ := by
  rw [mul_comm (4*K),← div_le_iff₀ (by positivity : 0 < 4*K),mul_div_right_comm]
  refine h.band_lower (by positivity) ?_
  intro k hk he x
  apply norm_of_signed_bound hK he x (full B k b x)
  refine le_trans ?_ (hd k hk x)
  have hv := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hv
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [show K*(D/(4*K)) = D/4 by field_simp]
  linarith only [hv,hsmall]

omit [CompleteSpace E] in
private theorem norm_integral (X : Kin E) : (∫ k, ‖X k‖^2) = ‖X‖^2 := by
  have h := event_norm_sq MeasurableSet.univ X
  rw [event_univ,setIntegral_univ] at h
  exact h.symm

omit [CompleteSpace E] [InnerProductSpace ℂ E] in
private theorem norm_integrable (X : Kin E) : Integrable (fun k => ‖X k‖^2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp X).1).mp (Lp.memLp X)

omit [CompleteSpace E] in
theorem moment_bound (K : ℝ) (X : Kin E) (hX : Integrable (fun k => |k| * ‖X k‖^2)) :
    K * ‖X‖^2 ≤ (∫ k, |k| * ‖X k‖^2) + K * ‖band K X‖^2 := by
  rw [← norm_integral,← norm_integral (band K X),← integral_const_mul,← integral_const_mul,
    ← integral_add hX ((norm_integrable _).const_mul K)]
  apply integral_mono_ae ((norm_integrable _).const_mul K)
    (hX.add ((norm_integrable _).const_mul K))
  filter_upwards [band_ae K X] with k hk
  change K * ‖X k‖^2 ≤ |k| * ‖X k‖^2 + K * ‖band K X k‖^2
  rw [hk]
  by_cases hi : k ∈ Icc (-K) K
  · rw [indicator_of_mem hi]
    exact le_add_of_nonneg_left (by positivity)
  rw [indicator_of_notMem hi,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right (le_of_not_ge (mt abs_le.mp hi)) (sq_nonneg _)

omit [CompleteSpace E] in
theorem band_half {K : ℝ} (hK : 0 < K) (X : Kin E) (hu : ‖X‖ = 1)
    (hX : Integrable (fun k => |k| * ‖X k‖^2)) (hx : (∫ k, |k| * ‖X k‖^2) ≤ K/2) :
    1/2 ≤ ‖band K X‖ := by
  have he : 1/2 ≤ ‖band K X‖^2 := by
    have hm := moment_bound K X hX
    rw [hu,one_pow,mul_one] at hm
    exact (mul_le_mul_iff_right₀ hK).mp (by linarith only [hm,hx])
  by_contra! hh
  have ho := pow_le_pow_left₀ (norm_nonneg _) hh.le 2
  linarith only [he,ho]

#print axioms FullGraph
#print axioms band
#print axioms band_ae
#print axioms band_mono
#print axioms FullGraph.band_lower
#print axioms FullGraph.band_scale
#print axioms moment_bound
#print axioms band_half

end ADM.Gowdy.VolumeGraph

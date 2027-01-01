import EinsteinLoopParts

/-! # Uniform remainders after subtracting coincident-time terms -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable {s t : ℝ} {U W : Profile}

theorem partial_bound (h : Controlled s t W) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g S r, r ∈ uIcc s t →
      ‖primitive s (modulate c S (W g)) r‖ ≤ C := by
  obtain ⟨M,hM,hb⟩ := h.bounded
  refine ⟨M * |t-s|,by positivity,fun g S r hr => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hr) hM)
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
  rw [modulate_norm]
  exact hb g x (uIcc_subset_uIcc_left hr (uIoc_subset_uIcc hx))

theorem pair_bound (hu : Controlled s t U) (hw : Controlled s t W) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g S, ‖pair s t c S (U g) (W g)‖ ≤ C := by
  obtain ⟨M,hM,hu'⟩ := hu.bounded
  obtain ⟨N,hN,hw'⟩ := partial_bound hw c
  refine ⟨M*N*|t-s|,by positivity,fun g S => ?_⟩
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => ?_)
  rw [norm_mul,RCLike.norm_conj,modulate_norm]
  exact mul_le_mul (hu' g r (uIoc_subset_uIcc hr)) (hw' g S r (uIoc_subset_uIcc hr))
    (norm_nonneg _) hM

theorem contact_bound (hu : Controlled s t U) (hw : Controlled s t W) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖contact s t c (U g) (W g)‖ ≤ C := by
  obtain ⟨M,hM,hu'⟩ := hu.bounded
  obtain ⟨N,hN,hw'⟩ := hw.bounded
  obtain ⟨A,hA⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn
    (size_smooth c).continuous.continuousOn
  refine ⟨M*(N*|A|)*|t-s|,by positivity,fun g => ?_⟩
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => ?_)
  have hx := uIoc_subset_uIcc hr
  rw [norm_mul,RCLike.norm_conj,raise,norm_mul]
  exact mul_le_mul (hu' g r hx) (mul_le_mul (hw' g r hx) ((hA r hx).trans (le_abs_self _))
    (norm_nonneg _) hN) (by positivity) hM

theorem estimate (hu : Controlled s t U) (hw : Controlled s t W) (c : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g S, 0 < S →
      ‖pair s t c S (U g) (W g) - face s t c S (U g) (W g) n‖ * S^(n+1) ≤ C := by
  induction n generalizing W with
  | zero =>
    obtain ⟨M,hM,h₁⟩ := contact_bound hu hw c
    obtain ⟨N,hN,h₂⟩ := pair_bound hu (hw.derivative c) c
    refine ⟨M+N,add_nonneg hM hN,fun g S hS => ?_⟩
    have he : ‖(S:ℂ)*Complex.I‖ = S := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS,Complex.norm_I,mul_one]
    rw [face,sub_zero,pow_one,← he,← norm_mul,he,transfer (hu.bump g) (hw.bump g)]
    exact (norm_sub_le _ _).trans (add_le_add (h₁ _) (h₂ g S))
  | succ n ih =>
    obtain ⟨C,hC,hb⟩ := ih (hw.derivative c)
    refine ⟨C,hC,fun g S hS => ?_⟩
    rw [pow_succ',← mul_assoc,remainder_step (hu.bump g) (hw.bump g) _ hS]
    exact hb g S hS

#print axioms pair_bound
#print axioms contact_bound
#print axioms estimate
end ADM.Quantum.HJ.TensorCubic.Loop

import TorusShearVacSpeed

/-! # A test of any proposed Hilbert-space continuation of the vacuum launch -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

open TorusQuantum (kernel shearQ shearP wavePhase radial)
open ScaleTT (Frame)
variable {S : Finset Site} {c s r x y : ℝ}

variable (b : Frame) (ρ : Width)

variable (hc : c ≠ 0)

open TorusQuantum (model chartAt momentum momentum_zero momentum_hom)
open ScaleQuantum (ket probability)
variable (S : Finset Site) (r : ℝ)

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Only the leading transition probabilities are required. The test
vectors need not be mutually orthogonal or be obtained as limits of a
prescribed family of embeddings. -/
def Reproduces (ψ : ℝ → E) : Prop :=
  ∀ n : ℕ, 0 < n → 0 < response b ρ hc S r n →
    ∃ e : E, ‖e‖ = 1 ∧ ⟪e,ψ r⟫_ℂ = 0 ∧
      Tendsto (fun t => ‖⟪e,ψ t⟫_ℂ‖^2 / (t-r)^2) (𝓝[≠] r)
        (𝓝 (response b ρ hc S r n))

theorem infinite_speed {ψ : ℝ → E} (h : Reproduces b ρ hc S r ψ) (B : ℝ) :
    ∀ᶠ t in 𝓝[≠] r, ∀ z : ℂ, B < ‖ψ t - z • ψ r‖^2 / (t-r)^2 := by
  obtain ⟨n,hn,hb,_⟩ := detector b ρ hc S r (max B 0)
  obtain ⟨e,he,h0,ht⟩ := h n hn ((le_max_right _ _).trans_lt hb)
  filter_upwards [ht.eventually (lt_mem_nhds ((le_max_left _ _).trans_lt hb))] with t hB
  intro z
  have hi := norm_inner_le_norm (𝕜 := ℂ) e (ψ t - z • ψ r)
  rw [he,one_mul,inner_sub_right,inner_smul_right,h0,mul_zero,sub_zero] at hi
  exact lt_of_lt_of_le hB (div_le_div_of_nonneg_right (pow_le_pow_left₀
    (norm_nonneg _) hi _) (sq_nonneg _))

theorem no_tangent {ψ : ℝ → E} (h : Reproduces b ρ hc S r ψ) :
    ¬ DifferentiableAt ℝ ψ r := by
  intro hd
  have he := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).norm.pow 2
  obtain ⟨t,ht,hv⟩ := ((infinite_speed b ρ hc S r h (‖deriv ψ r‖^2+1)).and
    (he.eventually (gt_mem_nhds (lt_add_one _)))).exists
  specialize ht 1
  simp only [one_smul] at ht
  simp only [slope_def_module,norm_smul,norm_inv,Real.norm_eq_abs,mul_pow,inv_pow,sq_abs] at hv
  rw [div_eq_mul_inv,mul_comm] at ht
  exact lt_asymm ht hv

/-- No candidate vector has even the prescribed moduli of the
transverse amplitudes of a derivative. -/
theorem no_velocity (V : E) :
    ¬ ∀ n : ℕ, 0 < n → 0 < response b ρ hc S r n → ∃ e : E, ‖e‖ = 1 ∧
      ‖⟪e,V⟫_ℂ‖^2 = response b ρ hc S r n := by
  intro h
  obtain ⟨n,hn,hb,_⟩ := detector b ρ hc S r (‖V‖^2)
  obtain ⟨e,he,hg⟩ := h n hn ((sq_nonneg _).trans_lt hb)
  have hi := norm_inner_le_norm (𝕜 := ℂ) e V
  rw [he,one_mul] at hi
  exact hb.not_ge (hg ▸ pow_le_pow_left₀ (norm_nonneg _) hi 2)

#print axioms infinite_speed
#print axioms no_tangent
#print axioms no_velocity

end ADM.Quantum.TorusShearVac

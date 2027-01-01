import TorusQuantumSpeed

/-! # A continuum with the prescribed vacuum responses has infinite projective speed -/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open ScaleQuantum Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width) (hc : c ≠ 0)

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Only one vacuum experiment per shell is needed. There is no
assumption on mutual orthogonality, convergence of derivatives, phases,
the Hamiltonian domain, or identification of all finite-cutoff states. -/
def Reproduces (ψ : ℝ → E) (c r d : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ e : E, ‖e‖ = 1 ∧ ⟪e, ψ r⟫_ℂ = 0 ∧
    ∃ a : ℝ, speedRate c r d * (n:ℝ) ≤ a ∧
      Tendsto (fun t => ‖⟪e, ψ t⟫_ℂ‖^2 / (t-r)^2) (𝓝[≠] r) (𝓝 a)

include hc in
theorem infinite_speed {ψ : ℝ → E} {d : ℝ} (hd : 0 < d)
    (h : Reproduces ψ c r d) (B : ℝ) :
    ∀ᶠ t in 𝓝[≠] r, ∀ z : ℂ, B < ‖ψ t - z • ψ r‖^2 / (t-r)^2 := by
  obtain ⟨n,hn,hn'⟩ := speed_large hc r hd B
  obtain ⟨e,he,h0,a,ha,ht⟩ := h n hn
  filter_upwards [ht.eventually (lt_mem_nhds (hn'.trans_le ha))] with t hB
  intro z
  have hi := norm_inner_le_norm (𝕜 := ℂ) e (ψ t - z • ψ r)
  rw [he,one_mul,inner_sub_right,inner_smul_right,h0,mul_zero,sub_zero] at hi
  exact lt_of_lt_of_le hB (div_le_div_of_nonneg_right (pow_le_pow_left₀
    (norm_nonneg _) hi _) (sq_nonneg _))

include hc in
theorem no_derivative {ψ : ℝ → E} {d : ℝ} (hd : 0 < d) (h : Reproduces ψ c r d) :
    ¬ DifferentiableAt ℝ ψ r := by
  intro hψ
  have he := ((hasDerivAt_iff_tendsto_slope.mp hψ.hasDerivAt).norm.pow 2)
  obtain ⟨t,ht,hv⟩ := ((infinite_speed hc hd h (‖deriv ψ r‖^2+1)).and
    (he.eventually (gt_mem_nhds (lt_add_one _)))).exists
  specialize ht 1
  simp only [one_smul] at ht
  simp only [slope_def_module,norm_smul,norm_inv,Real.norm_eq_abs,mul_pow,inv_pow,sq_abs] at hv
  rw [div_eq_mul_inv,mul_comm] at ht
  exact lt_asymm ht hv

#print axioms infinite_speed
#print axioms no_derivative

end ADM.Quantum.TorusQuantum

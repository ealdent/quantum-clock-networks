import SplitGaussianPulseConvergence

/-! # Microscopic evolution of uniformly bounded weak solutions -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Finset Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
variable {β κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {s e τ : ℕ → ℝ} {t : ℝ}
  {U : ℕ → ℝ → Slice.Pair.Op H}

open ADM.Split.IID

variable {ψ : ℕ → ℝ → H} {C : ℝ} {x y : H} {w : ℕ → H}

theorem Pulse.gaussian_test (hp : Pulse J A (fun j => e j) ψ)
    (hJ : Realizes J) (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j)
    (h : GaussianMoments (rescale s A) V) (hτ : Tendsto τ atTop (𝓝 t))
    (hc : ∀ j r, ‖ψ j r‖ ≤ C) (hy : Tendsto (fun j => ψ j 0) atTop (𝓝 y))
    (u : Poly β κ) :
    Tendsto (fun j => phase (e j) (τ j/s j) * ⟪J u,ψ j (τ j/s j)⟫_ℂ) atTop
      (𝓝 ((Real.exp (-V*t^2/2):ℂ) * ⟪J u,y⟫_ℂ)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc 0 0)
  let f := fun j => amplitude J A e s ψ j u (τ j)
  let B := fun (j k : ℕ) => ‖J (((rescale s A j)^k) u)‖ * C
  have hi (k : ℕ) : Tendsto (fun j => f j k 0) atTop
      (𝓝 (gaussian (V:ℂ) k * ⟪J u,y⟫_ℂ)) := by
    simpa [f,amplitude,phase] using h.moving_power hJ (symmetric_rescale ha s) k u hy
  have hb (j k : ℕ) (r : ℝ) : ‖f j k r‖ ≤ B j k := by
    unfold f amplitude
    rw [norm_mul,phase_norm,one_mul]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hc j _) (norm_nonneg _))
  have hm (k : ℕ) : Tendsto (fun j => B j k) atTop
      (𝓝 (Real.sqrt ‖gaussian (V:ℂ) (2*k)‖ * (‖J u‖*C))) := by
    rw [←mul_assoc]
    exact (h.power_norm hJ (symmetric_rescale ha s) k u).mul_const _
  simpa only [f,amplitude,one_mul,pow_zero,Module.End.one_apply] using
    scalar_gaussian (mul_nonneg (norm_nonneg _) hC) hτ
      (fun j => hp.amplitude_derivative hJ (hs j) u (τ j)) hi hb hm

/-- Both states and the microscopic time may vary, subject to norm convergence. -/
theorem Pulse.gaussian (hp : Pulse J A (fun j => e j) ψ)
    (hJ : Realizes J) (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j)
    (h : GaussianMoments (rescale s A) V) (hτ : Tendsto τ atTop (𝓝 t))
    (hc : ∀ j r, ‖ψ j r‖ ≤ C) (hy : Tendsto (fun j => ψ j 0) atTop (𝓝 y))
    (hx : Tendsto w atTop (𝓝 x)) :
    Tendsto (fun j => phase (e j) (τ j/s j) * ⟪w j,ψ j (τ j/s j)⟫_ℂ) atTop
      (𝓝 ((Real.exp (-V*t^2/2):ℂ) * ⟪x,y⟫_ℂ)) := by
  let a := fun j => phase (e j) (τ j/s j) • ψ j (τ j/s j)
  let z := (Real.exp (-V*t^2/2):ℂ) • y
  have hb : ∃ M, ∀ᶠ j in atTop, ‖a j‖ ≤ M := by
    refine ⟨C,Eventually.of_forall fun j => ?_⟩
    unfold a
    rw [norm_smul,phase_norm,one_mul]
    exact hc _ _
  have ht (u : Poly β κ) : Tendsto (fun j => ⟪a j,J u⟫_ℂ) atTop (𝓝 ⟪z,J u⟫_ℂ) := by
    have hu : Tendsto (fun j => ⟪J u,a j⟫_ℂ) atTop (𝓝 ⟪J u,z⟫_ℂ) := by
      simp only [a,z,inner_smul_right]
      exact hp.gaussian_test hJ ha hs h hτ hc hy u
    simpa only [Function.comp_def,inner_conj_symm] using
      (Complex.continuous_conj.tendsto _).comp hu
  have hg := (Complex.continuous_conj.tendsto _).comp (moving hJ.dense hb ht hx)
  simpa only [Function.comp_def,inner_conj_symm,a,z,inner_smul_right] using hg

#print axioms Pulse.gaussian_test
#print axioms Pulse.gaussian
end ADM.SplitWick.Recovery

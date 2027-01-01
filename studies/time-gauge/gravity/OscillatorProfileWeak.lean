import OscillatorProfileState
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Weak clock equations on the entire completed Hilbert space -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- No differentiability or even continuity of the state in norm is assumed.
We ask for local norm bounds only on each affine line and for derivatives
tested against fixed elements of the common polynomial core. -/
structure Solution (m c : ℝ) (Ψ : R → Space) : Prop where
  speed : c ≠ 0
  bounded : ∀ σ, Positive σ → ∀ r : R, ∃ M : ℝ,
    ∀ᶠ t : ℝ in 𝓝 0, ‖Ψ (σ + t • r)‖ ≤ M
  weak : ∀ σ, Positive σ → ∀ (r : R) (p : P),
    HasDerivAt (fun t : ℝ => ⟪embed p,Ψ (σ + t • r)⟫_ℂ)
      ((-Complex.I / (c:ℂ)) * ⟪embed (generator m (rate r σ) p),Ψ σ⟫_ℂ) 0

theorem state_weak (m c : ℝ) (σ₀ : R) {σ : R} (h : Positive σ)
    (r : R) (ψ : Space) (p : P) :
    HasDerivAt (fun t : ℝ => ⟪embed p,state m c σ₀ (σ + t • r) ψ⟫_ℂ)
      ((-Complex.I / (c:ℂ)) * ⟪embed (generator m (rate r σ) p),state m c σ₀ σ ψ⟫_ℂ) 0 := by
  have a := evolve_variation m (variation_clock c σ₀ (Variation.line σ r)
    (by simpa using h)) p
  have d := a.inner ℂ (hasDerivAt_const (0:ℝ) ψ)
  simp only [zero_smul,add_zero,inner_zero_right,zero_add,generator_smul,map_smul,
    inner_smul_left,Complex.conj_I,Complex.ofReal_inv,map_inv₀,Complex.conj_ofReal,
    evolve_move] at d
  simpa only [state,div_eq_mul_inv,mul_assoc] using d

theorem state_solution (m : ℝ) {c : ℝ} (hc : c ≠ 0) (σ₀ : R) (ψ : Space) :
    Solution m c (fun σ => state m c σ₀ σ ψ) where
  speed := hc
  bounded _ _ _ := ⟨‖ψ‖, Eventually.of_forall fun _ => (state_norm _ _ _ _ _).le⟩
  weak _ h r p := state_weak m c σ₀ h r ψ p

/-- How to differentiate a pairing against a moving test. Local boundedness
absorbs the norm-small remainder of the difference quotient. -/
theorem moving_test {u v : ℝ → Space} {d : Space} {b : ℂ}
    (hu : HasDerivAt u d 0)
    (hv : ∃ M : ℝ, ∀ᶠ t in 𝓝 0, ‖v t‖ ≤ M)
    (hd : ContinuousAt (fun t => ⟪d,v t⟫_ℂ) 0)
    (hb : HasDerivAt (fun t => ⟪u 0,v t⟫_ℂ) b 0) :
    HasDerivAt (fun t => ⟪u t,v t⟫_ℂ) (⟪d,v 0⟫_ℂ + b) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hu hb ⊢
  simp only [zero_add] at hu hb ⊢
  obtain ⟨M,hm⟩ := hv
  have small : Tendsto (fun t : ℝ => ⟪t⁻¹ • (u t - u 0) - d,v t⟫_ℂ)
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have e := (hu.sub (tendsto_const_nhds (x := d))).norm.mul_const M
    rw [sub_self,norm_zero,zero_mul] at e
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ e
    filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  have a := (small.add (tendsto_nhdsWithin_of_tendsto_nhds hd.tendsto)).add hb
  rw [zero_add] at a
  refine a.congr' (Eventually.of_forall fun t => ?_)
  rw [inner_sub_left,sub_add_cancel,←Complex.coe_smul,inner_smul_left,
    Complex.conj_ofReal,inner_sub_left]
  simp only [←Complex.coe_smul,smul_eq_mul]
  ring

#print axioms state_weak
#print axioms state_solution
#print axioms moving_test
end ADM.Quantum.HalfFock.Oscillator.Profile

import TorusUncertaintyOverlap

/-! # Probability bounds for arbitrary positive states on the bounded observables -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {h a b : ℝ} (W : Weyl H h)

private theorem two_tests {x y ψ : H} {δ : ℝ} (hd : 0 ≤ δ)
    (ha : (⟪ψ,x⟫_ℂ).re = ‖x‖^2) (hb : (⟪ψ,y⟫_ℂ).re = ‖y‖^2)
    (hxy : (⟪x,y⟫_ℂ).re ≤ δ * ‖x‖ * ‖y‖) :
    ‖x‖^2 + ‖y‖^2 ≤ (1 + δ) * ‖ψ‖^2 := by
  let S := ‖x‖^2 + ‖y‖^2
  have hu : ‖x+y‖^2 ≤ (1+δ)*S := by
    rw [norm_add_sq (𝕜:=ℂ)]
    change ‖x‖^2 + 2 * (⟪x,y⟫_ℂ).re + ‖y‖^2 ≤ _
    unfold S
    nlinarith only [hxy,mul_nonneg hd (sq_nonneg (‖x‖ - ‖y‖))]
  have hv : S ≤ ‖ψ‖ * ‖x+y‖ := by
    have e : (⟪ψ,x+y⟫_ℂ).re ≤ _ := re_inner_le_norm (𝕜:=ℂ) ψ (x+y)
    rw [inner_add_right,Complex.add_re,ha,hb] at e
    exact e
  have hs : 0 ≤ S := by unfold S; positivity
  rcases hs.eq_or_lt with h0|h0
  · change S ≤ _
    rw [← h0]
    positivity
  refine le_of_mul_le_mul_right ?_ h0
  calc
    S * S = S^2 := (sq _).symm
    _ ≤ (‖ψ‖*‖x+y‖)^2 := pow_le_pow_left₀ hs hv _
    _ = ‖ψ‖^2 * ‖x+y‖^2 := mul_pow _ _ _
    _ ≤ ‖ψ‖^2 * ((1+δ)*S) := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ = _ := by ring

/-- The coefficient depends only on the phase-space area. -/
def excess (h a b : ℝ) := Real.sqrt (2*a*b/(π*|h|))

theorem Weyl.vector_bound (hh : h ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (x p : ℝ) (ψ : H) :
    ‖W.q.cut (window x a) ψ‖^2 + ‖W.p.cut (window p b) ψ‖^2 ≤
      (1 + excess h a b) * ‖ψ‖^2 := by
  refine two_tests (Real.sqrt_nonneg _) (W.q.test measurable_window ψ)
    (W.p.test measurable_window ψ) ?_
  let ξ := W.q.cut (window x a) ψ
  let η := W.p.cut (window p b) ψ
  have e : ⟪W.p.cut (window p b) ξ,η⟫_ℂ = ⟪ξ,η⟫_ℂ := by
    rw [W.p.adj _ measurable_window,W.p.repro measurable_window]
  rw [← e]
  exact (re_inner_le_norm (𝕜:=ℂ) _ η).trans
    (mul_le_mul_of_nonneg_right (W.overlap hh ha hb x p ψ) (norm_nonneg η))

/-- The real part of a normalized state. Positivity is tested by quadratic forms,
    so the proof needs neither a trace density nor a preferred Hilbert basis. -/
structure Expectation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  read : (H →L[ℂ] H) →ₗ[ℝ] ℝ
  unit : read 1 = 1
  positive : ∀ A, (∀ ψ, 0 ≤ (⟪ψ,A ψ⟫_ℂ).re) → 0 ≤ read A

variable (σ : Expectation H)

theorem Expectation.mono {A B : H →L[ℂ] H}
    (h : ∀ ψ, (⟪ψ,A ψ⟫_ℂ).re ≤ (⟪ψ,B ψ⟫_ℂ).re) : σ.read A ≤ σ.read B := by
  apply sub_nonneg.mp
  rw [← map_sub]
  refine σ.positive _ fun ψ => ?_
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
  exact sub_nonneg.mpr (h ψ)

theorem Expectation.upper {A : H →L[ℂ] H} {c : ℝ}
    (h : ∀ ψ, (⟪ψ,A ψ⟫_ℂ).re ≤ c * ‖ψ‖^2) : σ.read A ≤ c := by
  have e : σ.read A ≤ σ.read (c • (1 : H →L[ℂ] H)) := by
    refine σ.mono fun ψ => ?_
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      ← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]
    exact (h ψ).trans_eq (congrArg (c * ·) (inner_self_eq_norm_sq (𝕜:=ℂ) ψ).symm)
  rwa [map_smul,σ.unit,smul_eq_mul,mul_one] at e

theorem Expectation.probability (A : Spectral H) {S : Set ℝ} (hS : MeasurableSet S) :
    σ.read (A.cut S) ∈ Icc (0:ℝ) 1 := by
  refine ⟨σ.positive _ (fun ψ => by rw [A.test hS]; positivity),σ.upper fun ψ => ?_⟩
  rw [A.test hS,one_mul,← A.mass _ hS,← A.total]
  exact measureReal_mono (subset_univ _)

theorem Weyl.sum_bound (hh : h ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (x p : ℝ) :
    σ.read (W.q.cut (window x a)) + σ.read (W.p.cut (window p b)) ≤ 1 + excess h a b := by
  rw [← map_add]
  refine σ.upper fun ψ => ?_
  rw [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,
    W.q.test measurable_window,W.p.test measurable_window]
  exact W.vector_bound hh ha hb x p ψ

#print axioms Weyl.vector_bound
#print axioms Expectation.probability
#print axioms Weyl.sum_bound
end ADM.Quantum.TorusAtlas.Uncertainty

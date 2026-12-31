import SliceInterferenceCorrectionProtocol

/-! # Quantitative cost of a phase-selective readout in the shear clock -/
noncomputable section
namespace ADM.Slice.Interference
open Filter Set MeasureTheory Shift Pair
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ξ ζ : H} {d r s t σ τ : ℝ}

open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
variable {s₀ c a T ε p : ℝ} {u : Atlas s₀ c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}
variable {A B M : Op H} {f : ℝ → ℝ}

variable (q : Launch u a j p T ε γ)

/-- Half the shear change between the arms is one off-diagonal matrix
element in the phase basis, with real part taken in the measuring state. -/
theorem shear_cross (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) :
    -(⟪state d ξ 1,Family.shear q 0 (state d ξ (-1))⟫_ℂ).re =
      (Family.probability q ξ d - Family.probability q ξ 0)/2 := by
  obtain ⟨h₁,h₂⟩ := shear_orthogonal q hd hT hξ (Commute.refl _)
  rw [state,state,map_join,inner_join,h₁,h₂,Family.probability,Family.probability,
    Family.effect_mean,Family.effect_mean,U_zero,LinearIsometryEquiv.norm_map]
  norm_num [Complex.div_re,Complex.normSq_apply]
  ring

theorem selective_bound {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hb : IsSelfAdjoint B) (hp : B x = x) (hm : B y = 0) (M : Op H) :
    -(⟪x,M y⟫_ℂ).re ≤ ‖B*M-M*B‖ := by
  have he : ⟪x,(B*M-M*B) y⟫_ℂ = ⟪x,M y⟫_ℂ := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,hm,map_zero,sub_zero,
      ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,hb,hp]
  rw [← he]
  refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans ?_))
  rw [hx,one_mul]
  simpa only [hy,mul_one] using (B*M-M*B).le_opNorm y

theorem perfect_cost (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (hn : ‖ξ‖ = 1)
    (hb : IsSelfAdjoint B)
    (hp : B (state d ξ 1) = state d ξ 1) (hm : B (state d ξ (-1)) = 0) :
    Quantum.Motion.Readout.speed u a j p * d / 2 ≤
      ‖B * Family.shear q 0 - Family.shear q 0 * B‖ := by
  have h : Supported (Family.center T) ξ :=
    support_mono hξ (Icc_subset_Icc (by linarith) (by linarith))
  have ht : |d| ≤ T/4 := by rw [abs_of_pos hd]; linarith
  have h₀ : |(0:ℝ)| ≤ T/4 := by rw [abs_zero]; linarith
  have hgap := Family.probability_rate q hn h h₀ ht hd.le
  rw [sub_zero] at hgap
  have he := selective_bound (state_norm hd hξ hn (by norm_num : (1:ℝ)^2 = 1))
    (state_norm hd hξ hn (by norm_num : (-1:ℝ)^2 = 1)) hb hp hm (Family.shear q 0)
  rw [shear_cross q hd hT hξ] at he
  exact (div_le_div_of_nonneg_right hgap (show (0:ℝ) ≤ 2 by norm_num)).trans he

/-- A packet-shape-independent lower bound for the explicit projection. -/
theorem fuse_cost (hd : 0 < d) (hT : d/2+d ≤ T/8) :
    0 < Quantum.Motion.Readout.speed u a j p * d / 2 ∧
    Quantum.Motion.Readout.speed u a j p * d / 2 ≤
      ‖fuse d * Family.shear q 0 - Family.shear q 0 * fuse d‖ := by
  obtain ⟨ψ,hn,hψ⟩ := exists_localized (half_pos hd)
  obtain ⟨hp,hm⟩ := fuse_split hd hψ
  exact ⟨half_pos (mul_pos (Quantum.Motion.Readout.speed_pos (Signal.radius_pos q) q.clock) hd),
    perfect_cost q hd hT hψ hn (fuse_self d) hp hm⟩

#print axioms shear_cross
#print axioms selective_bound
#print axioms perfect_cost
#print axioms fuse_cost

end ADM.Slice.Interference

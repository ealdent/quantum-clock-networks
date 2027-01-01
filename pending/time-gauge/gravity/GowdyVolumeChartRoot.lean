import GowdyVolumeChartBase
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! # A norm-continuous choice of factor on the original Hilbert space

Positive quadratic forms annihilate the negative spectral part. The
continuous functional calculus then supplies a square root throughout
the path, including times where zero belongs to the spectrum. -/

noncomputable section
namespace ADM.Gowdy.VolumeChart
open Filter History MeasureTheory Set VolumeProp VolumeTrace VolumeFlow VolumeCurrent
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local instance operators : CStarAlgebra (E →L[ℂ] E) where

private def down (t : ℝ) : ℝ := Real.sqrt (-t)

private theorem down_cont : Continuous down := continuous_id.neg.sqrt

private theorem square_relation (t : ℝ) :
    down t * t * down t + (down t * down t) * (down t * down t) = 0 := by
  rw [show down t * t * down t = (down t * down t) * t by ring]
  by_cases ht : 0 ≤ t
  · simp [down,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ht)]
  rw [down,Real.mul_self_sqrt (neg_nonneg.mpr (le_of_not_ge ht))]
  ring

private theorem sqrt_relation (t : ℝ) :
    Real.sqrt t * Real.sqrt t = t + down t * down t := by
  by_cases ht : 0 ≤ t
  · simp [down,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ht),Real.mul_self_sqrt ht]
  rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ht),down,
    Real.mul_self_sqrt (neg_nonneg.mpr (le_of_not_ge ht))]
  ring

private theorem relation (C : E →L[ℂ] E) (hc : IsSelfAdjoint C) :
    let N := cfc down C
    N * C * N + (N*N) * (N*N) = 0 := by
  have h := congrArg (fun φ : ℝ → ℝ => cfc φ C) (funext square_relation)
  have hd := down_cont.continuousOn (s := spectrum ℝ C)
  have he : ContinuousOn (fun t : ℝ => t) (spectrum ℝ C) := continuousOn_id
  dsimp only at h
  rw [cfc_add C _ _ ((hd.mul he).mul hd) ((hd.mul hd).mul (hd.mul hd)),
    cfc_mul _ _ _ (hd.mul he) hd,cfc_mul _ _ _ hd he,cfc_id' ℝ C hc,
    cfc_mul _ _ _ (hd.mul hd) (hd.mul hd),cfc_mul _ _ _ hd hd,cfc_const_zero] at h
  exact h

private theorem no_negative (C : E →L[ℂ] E) (hc : IsSelfAdjoint C)
    (hp : ∀ v, 0 ≤ (⟪v,C v⟫_ℂ).re) : cfc down C * cfc down C = 0 := by
  let N := cfc down C
  have hs : ContinuousLinearMap.adjoint N = N :=
    (show IsSelfAdjoint N from IsSelfAdjoint.cfc).star_eq
  have hh (u v : E) : ⟪u,N v⟫_ℂ = ⟪N u,v⟫_ℂ := by
    conv_lhs => rhs; rw [← hs]
    rw [ContinuousLinearMap.adjoint_inner_right]
  ext1 v
  have ht := congrArg (fun D : E →L[ℂ] E => (⟪v,D v⟫_ℂ).re) (relation C hc)
  change (⟪v,N (C (N v)) + N (N (N (N v)))⟫_ℂ).re = (⟪v,(0:E)⟫_ℂ).re at ht
  rw [inner_add_right,hh v (C (N v)),hh v (N (N (N v))),hh (N v) (N (N v)),
    Complex.add_re,inner_zero_right,Complex.zero_re] at ht
  have hn : (⟪N (N v),N (N v)⟫_ℂ).re = ‖N (N v)‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  change N (N v) = 0
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith [hp (N v),sq_nonneg ‖N (N v)‖]

private theorem root_square (C : E →L[ℂ] E) (hc : IsSelfAdjoint C)
    (hp : ∀ v, 0 ≤ (⟪v,C v⟫_ℂ).re) :
    cfc Real.sqrt C * cfc Real.sqrt C = C := by
  have h := congrArg (fun φ : ℝ → ℝ => cfc φ C) (funext sqrt_relation)
  have hd := down_cont.continuousOn (s := spectrum ℝ C)
  have he : ContinuousOn (fun t : ℝ => t) (spectrum ℝ C) := continuousOn_id
  dsimp only at h
  rw [cfc_mul _ _ _ Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn,
    cfc_add C _ _ he (hd.mul hd),cfc_id' ℝ C hc,cfc_mul _ _ _ hd hd,
    no_negative C hc hp,add_zero] at h
  exact h

variable (A : Model E)

def root (b : ℝ) : E →L[ℂ] E := cfc Real.sqrt (A.C b)

theorem root_self (b : ℝ) : IsSelfAdjoint (root A b) := IsSelfAdjoint.cfc

theorem root_positive (b : ℝ) (v : E) : 0 ≤ (⟪v,root A b v⟫_ℂ).re := by
  let q := fun t : ℝ => Real.sqrt (Real.sqrt t)
  let Q := cfc q (A.C b)
  have hq : Continuous q := Real.continuous_sqrt.sqrt
  have hs : ContinuousLinearMap.adjoint Q = Q :=
    (show IsSelfAdjoint Q from IsSelfAdjoint.cfc).star_eq
  have he : Q * Q = root A b := by
    change cfc q (A.C b) * cfc q (A.C b) = cfc Real.sqrt (A.C b)
    rw [← cfc_mul _ _ _ hq.continuousOn hq.continuousOn]
    apply cfc_congr
    intro t _
    exact Real.mul_self_sqrt (Real.sqrt_nonneg t)
  rw [← he,ContinuousLinearMap.mul_apply]
  have hh : ⟪v,Q (Q v)⟫_ℂ = ⟪Q v,Q v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right Q,hs]
  rw [hh]
  exact (sq_nonneg _).trans_eq (inner_self_eq_norm_sq (𝕜 := ℂ) (Q v)).symm

theorem root_cont : Continuous (root A) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  let r := ‖A.C b‖ * ‖(1 : E →L[ℂ] E)‖ + 1
  have hr : ∀ᶠ t in 𝓝 b, ‖A.C t‖ * ‖(1 : E →L[ℂ] E)‖ < r :=
    ((A.C_cont.norm.mul continuous_const).continuousAt).eventually
      (gt_mem_nhds (by dsimp [r]; linarith))
  have hb : ∀ᶠ t in 𝓝 b, spectrum ℝ (A.C t) ⊆ Metric.closedBall (0:ℝ) r := by
    filter_upwards [hr] with t ht
    exact (spectrum.subset_closedBall_norm_mul (A.C t)).trans (Metric.closedBall_subset_closedBall ht.le)
  exact A.C_cont.continuousAt.cfc (isCompact_closedBall (0:ℝ) r) Real.sqrt hb
    (Eventually.of_forall A.C_sa) Real.continuous_sqrt.continuousOn

def canonical : Factor A E where
  B := root A
  cont := root_cont A
  square b := by
    have h : ContinuousLinearMap.adjoint (root A b) = root A b := (root_self A b).star_eq
    rw [h]
    exact root_square (A.C b) (A.C_sa b) (A.C_pos b)

theorem canonical_B (b : ℝ) : (canonical A).B b = root A b := rfl

#print axioms operators
#print axioms root
#print axioms root_positive
#print axioms canonical_B
#print axioms root_self
#print axioms root_cont
#print axioms canonical

end ADM.Gowdy.VolumeChart

import TorusSharpObstruction
import TorusSharpTailSeries
import TorusSharpSmooth
import TorusSharpPlateau

/-! # An asymptotically flat shear and the canonical momentum -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory AntiWick
open scoped Real
variable {f : ℝ → ℝ} {a C : ℝ}

open NormalField ShearLift
open AntiWick.Infinite Osgood
open scoped NNReal

variable {D : Type} [AddCommGroup D] [Module ℂ D]
  {j : D →ₗ[ℂ] ↥neutral} {U P : Op D} {x : D} {i : Fin 5}
  {h k M : ℝ} {A : Detector}

variable (hf : Continuous f) (hC : ∀ t, |f t| ≤ C)
  (hA : ∀ z, A.value z = f (z (.inl i)).re)
  (hx : j x = vacuum) (hu : ∀ y, j (U y) = A.act (j y))
  (hh : 0 < h) (y : ↥neutral) (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
include hf hC hA hx hu hh ad

/-- Including the critical exponent. A finite adjoint action at the
vacuum is enough to exclude a canonical generator. -/
theorem no_fast_tail {d : ℝ} (hd : 0 < d) (ht : ∀ t, smear f t ≤ d)
    (he : ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, d - smear f t ≤ B * Real.exp (-(t^2)/4)) :
    actAt h P U ≠ 1 := by
  let m := C+d
  have hm : 0 < m := add_pos_of_nonneg_of_pos ((abs_nonneg _).trans (hC 0)) hd
  have hc : Continuous (level C m f) := ((smear_continuous hf hC).add continuous_const).div_const m
  have h0 (t) : 0 ≤ level C m f t :=
    div_nonneg (by linarith only [(abs_le.mp (smear_le hf hC t)).1]) hm.le
  have h1 (t) : level C m f t ≤ 1 :=
    (div_le_iff₀ hm).mpr (by dsimp [m]; linarith only [ht t])
  apply tail_excludes_normalized_ccr hc h0 h1 _ hh x y ad (compatible_sym hu) C hm
    (physical_moment hf hC C m hA hx hu)
  obtain ⟨B,hB,hb⟩ := he
  refine ⟨B/m,div_pos hB hm,?_⟩
  filter_upwards [hb] with t h
  rw [level,one_sub_div hm.ne',div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hm.le
  dsimp [m]
  linarith

/-- The output may approach its upper edge strictly from below,
or overshoot the plateau and attain a larger maximum at finite position. -/
theorem no_plateau {d R : ℝ} (hd : 0 < d) (hR : ∀ x, R ≤ x → f x = d)
    (hn : Tendsto f atBot (𝓝 (-d))) : actAt h P U ≠ 1 := by
  rcases plateau_max hf hC hR hn hd with ht|⟨r,hr,he⟩
  · apply no_fast_tail hf hC hA hx hu hh y ad hd ht
    obtain ⟨B,hB,hb⟩ := plateau_tail hf hC hR
    refine ⟨B,hB,?_⟩
    filter_upwards [hb] with t h
    exact ((le_abs_self _).trans h).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])) hB.le)
  · obtain ⟨K,hL⟩ := smear_regular hf hC
    exact no_peak hf hC hA hx hu hh y ad hL hr
      (add_pos_of_nonneg_of_pos ((abs_nonneg _).trans (hC 0)) (hd.trans he))
#print axioms no_fast_tail
#print axioms no_plateau

end ADM.Quantum.Sharp

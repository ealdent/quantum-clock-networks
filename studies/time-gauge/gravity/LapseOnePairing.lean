import LapseOneEntries

/-! # The real weak pairing in the metric representation -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500
open Torus TorusSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {a d : Ω → ℝ} {l p : R} {c : ℝ}

def row (v x : Torus.State μ F) (z : Ω) := realPair (v z) (x z)

theorem row_int (v x : Torus.State μ F) : Integrable (row v x) μ :=
  (L2.integrable_inner (𝕜:=ℂ) v x).re

theorem row_mean (v x : Torus.State μ F) : ∫ z, row v x z ∂μ = realPair v x := by
  rw [realPair,L2.inner_def]
  exact integral_re (L2.integrable_inner (𝕜:=ℂ) v x)

theorem row_bound (v x : Torus.State μ F) : (∫ z, |row v x z| ∂μ) ≤ ‖v‖ * ‖x‖ := by
  have h (y : Torus.State μ F) :
      MemLp (fun z => ‖y z‖) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact (Lp.memLp _).norm
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) (h v) (h x)
  have ht : Integrable (fun z => ‖v z‖ * ‖x z‖) μ :=
    (Lp.memLp v).norm.integrable_mul (Lp.memLp x).norm
  refine le_trans (integral_mono (row_int v x).abs ht fun z =>
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) ?_
  have hy (y : Torus.State μ F) : (∫ z, ‖y z‖^2 ∂μ) = ‖y‖^2 := rho_norm y
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,hy,Real.sqrt_sq (norm_nonneg _)] using hh

theorem row_scale {x y : Torus.State μ F} (v : Torus.State μ F)
    (h : ∀ᵐ z ∂μ, y z = (a z : ℂ) • x z) :
    (fun z => a z * row v x z) =ᵐ[μ] row v y := by
  filter_upwards [h] with z hz
  simp only [row,hz,realPair,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

theorem row_move {v x y w : Torus.State μ F} (h : ∀ᵐ z ∂μ, y z = (a z : ℂ) • x z)
    (hv : ∀ᵐ z ∂μ, w z = (a z : ℂ) • v z) :
    realPair w x = realPair v y := by
  rw [← row_mean,← row_mean]
  apply integral_congr_ae
  filter_upwards [h,hv] with z hz hw
  simp only [row,hw,hz,realPair,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
#print axioms row_int
#print axioms row_mean
#print axioms row_bound
#print axioms row_scale
#print axioms row_move

end ADM.LapseShell.One

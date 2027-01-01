import SplitArealMatch
import SplitAxialRate

/-! # Read time from a timelike geometric area and match the finite canonical clock -/
noncomputable section
namespace ADM.Split.Areal
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped ContDiff
open SplitADM Repeat
open AxialData (Longitudinal)
open Gowdy (Field)
variable {p t : ℝ} {a : R}

open Gowdy (halfPlane)
variable {φ γ ψ η : Field}

/-- Metric area in the oriented parameter. -/
theorem clock (hp : p ≠ 0) (ht : t ≠ 0) (φ γ : Field) (x τ : ℝ) (hτ : 0 < epoch p t τ) :
    area p t φ γ (epoch p t τ,x) = 1 - t * p * τ :=
  (Gowdy.AxialScale.area_eq (scale_pos hp ht) φ γ _ hτ).trans (area_parameter hp ht τ)

theorem timelike (hp : p ≠ 0) (ht : t ≠ 0) (φ γ : Field) (z : ℝ × ℝ) (hz : 0 < z.1) :
    Gowdy.gradientNorm (dual p t φ γ) (area p t φ γ) z < 0 :=
  Gowdy.AxialScale.area_timelike (scale_pos hp ht) φ γ z hz

theorem unique_reading (hp : p ≠ 0) (ht : t ≠ 0) (φ γ : Field) (x : ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∃! τ : ℝ, 0 < epoch p t τ ∧ area p t φ γ (epoch p t τ,x) = r := by
  have hd := mul_ne_zero ht hp
  have he : 1 - t * p * ((1-r)/(t*p)) = r := by field_simp; ring
  have hh := ((domain hp ht _).mpr (he.symm ▸ hr : 0 < 1 - t * p * ((1-r)/(t*p))))
  refine ⟨(1-r)/(t*p), ⟨hh, (clock hp ht φ γ x _ hh).trans he⟩, ?_⟩
  intro τ hτ
  have hk := (clock hp ht φ γ x _ hτ.1).symm.trans hτ.2
  exact (eq_div_iff hd).mpr (by linarith)

/-- A normalized physical area r designates exactly one Gowdy time T. -/
theorem time_of_area (hp : p ≠ 0) (ht : t ≠ 0) (φ γ : Field) {T : ℝ} (hT : 0 < T)
    (x r : ℝ) : area p t φ γ (T,x) = r ↔ T = start p t * r := by
  rw [area,Gowdy.AxialScale.area_eq (scale_pos hp ht) φ γ _ hT,start]
  have hn := (scale_pos hp ht).ne'
  change scale p t * T = r ↔ T = (scale p t)⁻¹ * r
  rw [mul_comm _ r, ← div_eq_mul_inv, eq_div_iff hn, mul_comm T]

theorem clock_rate (hp : p ≠ 0) (ht : t ≠ 0) (φ γ : Field) (x : ℝ) :
    HasDerivAt (fun τ => area p t φ γ (epoch p t τ,x)) (-t * p) 0 := by
  rw [neg_mul,←signed_scale]
  exact Gowdy.AxialSlice.area_deriv (start_pos hp ht) (scale_pos hp ht) _ _ _ _

theorem grid_rate (hp : p ≠ 0) (ht : t ≠ 0) (φ γ : Field) (x : ℝ) (n : ℕ) (X : Vec R) (a : R) :
    let rate := deriv (fun τ => area p t φ γ (epoch p t τ,x)) 0
    poisson AxialData.meanArea ((normal 1).grid n + (NodeShift.spatial X).grid n)
        (restrict n (seed p a t)) = rate ∧
    poisson AxialData.meanArea ((Laplace.normalEdge 1).grid n + (NodeShift.spatial X).grid n)
        (restrict n (seed p a t)) = rate := by
  dsimp only
  rw [(clock_rate hp ht φ γ x).deriv,seed,AxialData.restrict_smooth]
  exact AxialData.meanArea_clock _ _ _ _ _

#print axioms clock
#print axioms timelike
#print axioms unique_reading
#print axioms time_of_area
#print axioms clock_rate
#print axioms grid_rate

end ADM.Split.Areal

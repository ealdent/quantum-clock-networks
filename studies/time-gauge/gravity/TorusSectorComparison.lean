import TorusSectorMean

/-! # Summing the radial estimate over every occupation -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

variable {ι : Type} [Fintype ι] (F : ι → AllMode)
variable (g : Band ι) {ε d : ℝ}

def sampled (h : ℝ) (x : ↥neutral) := mean x fun μ => g.f (root F h μ)

theorem compare (he : 0 < ε) (hd : 0 < d)
    (hu : ∀ z w, dist z w < d → |g.f z - g.f w| ≤ ε + (excess ι B).f z)
    (hh : 0 ≤ h) (hx : ‖x‖ = 1) :
    |husimi x h (g.read F).f - sampled F g h x| ≤
      ε + husimi x h ((excess ι B).read F).f + h/d^2 * (Fintype.card ι : ℝ) := by
  have hl := (radial_hasSum F g h x).sub
    (mean_hasSum x (f:=fun μ => g.f (root F h μ)) (fun μ => g.range _))
  have hr := (((total hx).mul_right ε).add
    (radial_hasSum F (excess ι B) h x)).add
    ((total hx).mul_right (h/d^2 * (Fintype.card ι : ℝ)))
  rw [one_mul,one_mul] at hr
  apply abs_le.mpr
  constructor
  · refine hasSum_le ?_ hr.neg hl
    intro μ
    have hu' := mul_le_mul_of_nonneg_left
      (abs_le.mp (conditional_error F g he hd hu hh μ)).1 (sq_nonneg ‖x.val μ‖)
    simpa only [mul_neg,mul_add,mul_sub] using hu'
  · refine hasSum_le ?_ hl hr
    intro μ
    have hu' := mul_le_mul_of_nonneg_left
      (abs_le.mp (conditional_error F g he hd hu hh μ)).2 (sq_nonneg ‖x.val μ‖)
    simpa only [mul_add,mul_sub] using hu'

#print axioms compare

end ADM.Quantum.AntiWick.Infinite.Packet.Sector

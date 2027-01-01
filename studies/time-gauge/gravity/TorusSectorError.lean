import TorusSectorConditional

/-! # Quantitative radial comparison on a compact range -/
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

theorem conditional_error (he : 0 < ε) (hd : 0 < d)
    (hu : ∀ z w, dist z w < d → |g.f z - g.f w| ≤ ε + (excess ι B).f z)
    (hh : 0 ≤ h) (μ : AllOcc) :
    |conditional F g h μ - g.f (root F h μ)| ≤
      ε + conditional F (excess ι B) h μ + (h/d^2) * (Fintype.card ι : ℝ) := by
  have hi := (conditional_integrable F g h μ).sub
    ((Charge.mass μ).1.const_mul (g.f (root F h μ)))
  have h1 := (Charge.mass μ).1.const_mul ε
  have h2 := conditional_integrable F (excess ι B) h μ
  have h3 := (total_integral F μ).1.const_mul (h/d^2)
  have hp (z : Labels) := mul_le_mul_of_nonneg_right (variation F g he hd hu hh μ z)
    (show 0 ≤ Charge.density μ z from sq_nonneg _)
  simp only [Pi.sub_def] at hi
  have h4 := h1.add h2
  simp only [Pi.add_def] at h4
  have hq := abs_integral_le_integral_abs.trans (integral_mono hi.abs (h4.add h3) (by
    intro z
    specialize hp z
    rw [← abs_of_nonneg (show 0 ≤ Charge.density μ z from sq_nonneg _),
      ← abs_mul,abs_of_nonneg (show 0 ≤ Charge.density μ z from sq_nonneg _),
      sub_mul,add_mul,add_mul,mul_assoc (h/d^2)] at hp
    exact hp))
  simp only [Pi.add_apply,integral_sub (conditional_integrable F g h μ) ((Charge.mass μ).1.const_mul _),
    integral_add h4 h3,integral_add h1 h2,integral_const_mul,(total_integral F μ).2,
    (Charge.mass μ).2,mul_one] at hq
  exact hq

#print axioms conditional_error

end ADM.Quantum.AntiWick.Infinite.Packet.Sector

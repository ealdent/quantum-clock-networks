import TorusCounterflowPhase

/-! # Event control uniform over all bounded invariant tests -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace
open Charge (outside wave budget radius)
open Sector (Supported carrier carrier_iff Restricted vacuumSet)
open TorusAtlas.Clip.Defect (Escaped Regular)
open TorusAtlas.Clip.Boundary (particles)
open TorusRead (balanced balanced_unit)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open Chart (canonical)
variable {s c a r h : ℝ} {u : Atlas s c}

variable {U : Set Labels} {d : ℝ} {S : Finset Site} {b : Bool}

theorem aligned_zero (hr : 0 ≤ r) (hd : 0 < d) (hU : ∀ x : Labels,
    ‖target r b ∘ embed S - x ∘ embed S‖ < d → x ∈ U)
    {f : Labels → ℝ} (hi : ∀ j, Invariant (component j) f)
    (he : ∀ z, Real.sqrt h • z ∈ U → f z = 0) {z : Labels}
    (hz : dist (Sector.rad (embed S) (Real.sqrt h • z))
      (Sector.rad (embed S) (target r b)) < d) : f z = 0 := by
  obtain ⟨t,ht⟩ := same_radial hr b (Real.sqrt h • z)
  rw [← hi 0 t z]
  apply he
  rw [← turn_scale]
  apply hU
  rw [← dist_eq_norm,dist_comm]
  apply (dist_pi_lt_iff hd).mpr
  intro i
  rw [Function.comp_apply,Function.comp_apply,ht]
  exact (dist_pi_lt_iff hd).mp hz i

theorem ket_mass (μ : AllOcc) (hm : momentum μ = 0)
    (f : Labels → ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1) :
    (⟪(ket μ hm).val,operator f hf hb (ket μ hm).val⟫_ℂ).re =
      ∫ z, f z * Charge.density μ z ∂law AllMode := by
  rw [diagonal,Complex.ofReal_re,ket]
  simp only [analyze_basis]
  apply integral_congr_ae
  filter_upwards [mode_ae μ] with z hz
  rw [hz,Complex.norm_conj,Charge.density]

#print axioms aligned_zero
#print axioms ket_mass

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow

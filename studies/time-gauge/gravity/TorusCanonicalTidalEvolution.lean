import TorusCanonicalTidalCalibration

/-! Free propagation of one charged packet on the graph, with all scalar
metaplectic phases cancelling. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
open scoped Real ComplexConjugate
open ADM.Slice.Tidal
open HJ.Flow
open LatticeCharge (Site idx)
open Pair (width gain Matched)
open Real (exp)
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3300
set_option synthInstance.maxHeartbeats 300000

variable {s c t h ω : ℝ} {β : ScaleTT.Frame} {i : Site}
open AntiWick.Infinite (Space neutral)
open TorusSpace (Point)
open LatticeTT (freq pol turn)
open ADM.Slice.WaveSharp (angle)
variable {A : Finset Site} {x : Space} {δ : ℝ}

open Smear (Profile)
open AntiWick.Infinite (AllMode)

private theorem signed_phase {x' : Space} (hx : regular x) (hx' : regular x')
    {z : ℂ} (he : x' = z • x) (i : Site) (L : Bool → ℂ) :
    signedField i L x' = z • signedField i L x := by
  obtain ⟨_,h⟩ := hx
  obtain ⟨_,h'⟩ := hx'
  have lower_eq (j : AllMode) : fullAnnihilate j x' = z • fullAnnihilate j x := by
    refine lp.ext (funext fun μ => ?_)
    rw [fullAnnihilate_apply _ h',lp.coeFn_smul,Pi.smul_apply,
      fullAnnihilate_apply _ h,he,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  have raise_eq (j : AllMode) : fullCreate j x' = z • fullCreate j x := by
    refine lp.ext (funext fun μ => ?_)
    rw [lp.coeFn_smul,Pi.smul_apply]
    by_cases hj : j ∈ μ
    · obtain ⟨ν,rfl⟩ := Multiset.exists_cons_of_mem hj
      rw [fullCreate_cons _ h',fullCreate_cons _ h,he,lp.coeFn_smul,
        Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      ring
    rw [fullCreate_absent _ h' hj,fullCreate_absent _ h hj,smul_zero]
  simp only [signedField,raise_eq,lower_eq,Finset.smul_sum,smul_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  module

/-- Propagation in the finite, calibrated frames. -/
def between (s c : ℝ) (A : Finset Site) (r t : ℝ) : Motion :=
  ((meter s c A r).trans (propagate s c A r t)).trans (meter s c A t).symm

theorem between_good (s c : ℝ) (A : Finset Site) (r t : ℝ) :
    Admissible (between s c A r t) :=
  ((meter_spec s c A r).good.thenDo (wave_good s c A r t)).thenDo
    (meter_spec s c A t).good.inv

theorem between_phase (s t : ℝ) (hc : c ≠ 0) (A : Finset Site) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space,
      between s c A 0 t x = z • rotate (only A (wave s c t)) x := by
  obtain ⟨z,hz,he⟩ := frame_factor s c A t hc (meter_spec s c A 0) (meter_spec s c A t)
  refine ⟨z,hz,fun x => ?_⟩
  rw [between,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    he,map_smul,LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem between_launch (p : Profile δ) (s t η : ℝ) (hc : c ≠ 0)
    (hi : i ∈ A) (y : Point) (u : Slot) (hx : regular x) :
    packetField p u η y i (between s c A 0 t x) =
      between s c A 0 t (packetField p u (η+elapsed s c t) y i x) := by
  obtain ⟨z,_,he⟩ := between_phase s t hc A
  have hm := ((between_good s c A 0 t).domain x).mpr hx
  have hr := ((rotate_admissible (only A (wave s c t))).domain x).mpr hx
  have hθ : only A (wave s c t) i = siteFreq i * elapsed s c t :=
    (show only A (wave s c t) i = wave s c t i from if_pos hi).trans (wave_eq s c t i)
  rw [he (packetField ..),← rotate_packet p u η (elapsed s c t) y hθ hx]
  exact signed_phase hr hm (he x) _ _

#print axioms between_good
#print axioms between_launch
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl

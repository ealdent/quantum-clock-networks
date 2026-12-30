import ScaleTTPairFrames
import TorusChargeCostFrame

/-! # Oscillator normalization at the reference scale -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}

open TorusAtlas (Coord Atlas Ball)
open Chart (canonical)
open LatticeCharge (idx)
open LatticeAtlas (coefficient)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

/-- Widths at scale r, equivalently a = exp r. -/
def Matched (b : ScaleTT.Frame) (r : ℝ) :=
  ∀ i, b.width i ^ 2 = Real.exp r ^ 2 * wave i / 2

def free (r : ℝ) (x p : Coord) (i : Site) :=
  amplitudes p i / Real.exp r ^ 3 + Real.exp r * wave i ^ 2 * amplitudes x i / 4

variable {r : ℝ}

theorem matched_control (hm : Matched b r) : Controlled b := by
  let c := Real.exp r ^ 2 / 2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c + c⁻¹, by positivity, fun i => ?_⟩
  have hi := wave_pos i
  have hu : 1 ≤ wave i := TensorForm.freq_ge_one (TensorForm.forward_ne i.1.property)
  have hw : b.width i ^ 2 = c * wave i := by rw [hm]; unfold c; ring
  rw [hw,mul_inv]
  constructor
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hi.le
  exact mul_le_mul (le_add_of_nonneg_left hc.le)
    ((inv_le_one_of_one_le₀ hu).trans hu) (by positivity) (by positivity)

theorem instant_matched (r u : ℝ) (hu : 0 < u) :
    Matched (ScaleTT.Frame.instant r u hu) r :=
  ScaleTT.Frame.instant_width u hu r

theorem matched_site (hm : Matched b r) (x p : Coord) (i : Site) :
    siteCost (canonical b ρ x p) i = Real.exp r * free r x p i := by
  rw [site_formula,hm i,free]
  have hk := wave_pos i
  have ha := Real.exp_pos r
  field_simp
  ring

/-- The linear frequency moment is a times the free two-quadrature energy.
This identity concerns the free tensor symbol at the matching scale. -/
theorem matched_first (hm : Matched b r) (x p : Coord) :
    HasFirst (canonical b ρ x p) ∧ Summable (free r x p) ∧
      first (canonical b ρ x p) = Real.exp r * ∑' i, free r x p i := by
  have hs := controlled_sum b ρ (matched_control b hm) x p
  have he : siteCost (canonical b ρ x p) = fun i => Real.exp r * free r x p i :=
    funext (matched_site b ρ hm x p)
  refine ⟨(site_sum hs).summable,?_,?_⟩
  · rw [he] at hs
    exact (hs.mul_left (Real.exp r)⁻¹).congr (fun i => inv_mul_cancel_left₀
      (Real.exp_pos r).ne' _)
  rw [first,(site_sum hs).tsum_eq,he,tsum_mul_left]

variable {s c : ℝ} {d : TorusAtlas.State} (u : Atlas s c)

theorem matched_threshold (hd : Ball s u.t d) (hm : Matched b r) {B : ℝ} :
    Hard (canonical b ρ d.2.1 d.2.2) B ↔
      Real.exp r * (∑' i, free r d.2.1 d.2.2 i) + size (u.charge d) ≤ B := by
  obtain ⟨ha,_,he⟩ := matched_first b ρ hm d.2.1 d.2.2
  rw [chart_iff b ρ u hd,and_iff_right ha,he]

theorem matched_vacuum (hd : Ball s u.t d) (hm : Matched b r) :
    Hard (canonical b ρ d.2.1 d.2.2) (Real.exp r * ∑' i, free r d.2.1 d.2.2 i) ↔
      LatticeExact.Vacuum c (u.z d) (u.W d) := by
  obtain ⟨ha,_,he⟩ := matched_first b ρ hm d.2.1 d.2.2
  rw [← he,chart_exact b ρ u hd ha]

#print axioms instant_matched
#print axioms matched_first
#print axioms matched_threshold
#print axioms matched_vacuum

end ADM.Quantum.AntiWick.Infinite.Packet.Cost

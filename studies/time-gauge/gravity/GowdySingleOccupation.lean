import GowdySingleMoments
import GowdySingleInput

/-! # Excitation in the physical occupation basis, before propagation -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Operator.Spectrum Operator.Spectrum.Occupation

/-- The occupation law of the entire physical input. -/
def launchMass (S : Finset ℕ) (r : ℝ) (w : Balanced) :=
  ‖⟪fixedBasis w,prepared S r⟫_ℂ‖^2

theorem launchMass_sum (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) :
    HasSum (launchMass S r) 1 := by
  simpa only [prepared_unit S hr,one_pow] using Coordinates.norm_sq fixedBasis (prepared S r)

/-- Replace one factor by a definite balanced pair. -/
def selected (S : Finset ℕ) (r : ℝ) (i n : ℕ) : fixed :=
  ⟨slot (rings S r) i (Circular.state (n,n)),fun θ => by
    rw [shift,rotate_ring_slot,Circular.rotate]
    simp [Circular.charge,phase_zero]⟩

theorem selected_unit (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) (i n : ℕ) :
    ‖selected S r i n‖ = 1 := by
  change ‖slot (rings S r) i (Circular.state (n,n))‖ = 1
  rw [ring_slot_unit S hr]
  exact Circular.orthonormal.norm_eq_one _

def other (S : Finset ℕ) (r : ℝ) (i : ℕ) (w : Balanced) :=
  ⟪ket (fill (word w.val) i Position₂.h.val),
    ket (fill (rings S r) i Position₂.h.val)⟫_ℂ

theorem launch_factor (S : Finset ℕ) (r : ℝ) (i : ℕ) (w : Balanced) :
    launchMass S r w = ‖other S r i w‖^2 *
      ‖⟪Circular.state (w.val i),(rings S r).val i⟫_ℂ‖^2 := by
  rw [launchMass,fixedBasis_apply]
  change ‖⟪ket (word w.val),ket (rings S r)⟫_ℂ‖^2 = _
  rw [←slot_self (rings S r) i,slot_apply,inner_fill_right,norm_mul,mul_pow]
  rfl

theorem launch_support (S : Finset ℕ) (r : ℝ) (w : Balanced) (hw : launchMass S r w ≠ 0)
    (i : ℕ) : (w.val i).1 = (w.val i).2 ∧ (i ∉ S → w.val i = 0) := by
  have hn : ⟪Circular.state (w.val i),(rings S r).val i⟫_ℂ ≠ 0 := by
    intro h
    apply hw
    rw [launch_factor S r i,h,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
  by_cases hi : i ∈ S
  · rw [active hi] at hn
    exact ⟨Classical.byContradiction fun h => hn (ring_unbalanced r _ h),fun h => (h hi).elim⟩
  rw [inactive hi,←Circular.state_vacuum,orthonormal_iff_ite.mp Circular.orthonormal] at hn
  have h : w.val i = (0,0) := by
    by_contra h
    exact hn (if_neg h)
  exact ⟨by rw [h],fun _ => h⟩

theorem launch_marginal {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) {r : ℝ}
    (hr : 1 ≤ r) (n : ℕ) :
    HasSum (fun w : Balanced => if w.val i = (n,n) then launchMass S r w else 0)
      (pairMass r n) := by
  have h := Coordinates.norm_sq fixedBasis (selected S r i n)
  rw [selected_unit S hr,one_pow] at h
  have ha := h.mul_right (pairMass r n)
  rw [one_mul] at ha
  apply ha.congr_fun
  intro w
  rw [fixedBasis_apply]
  change _ = ‖⟪ket (word w.val),slot (rings S r) i (Circular.state (n,n))⟫_ℂ‖^2 * _
  rw [slot_apply,inner_fill_right,norm_mul,mul_pow]
  change _ = (‖other S r i w‖^2 * ‖⟪Circular.state (w.val i),Circular.state (n,n)⟫_ℂ‖^2) * _
  rw [orthonormal_iff_ite.mp Circular.orthonormal]
  by_cases hw : w.val i = (n,n)
  · rw [if_pos hw,if_pos hw,launch_factor S r i,hw,active hi,norm_one,one_pow,mul_one]
    rfl
  rw [if_neg hw,if_neg hw,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]

#print axioms launch_support
#print axioms launch_marginal

end ADM.Gowdy.Single

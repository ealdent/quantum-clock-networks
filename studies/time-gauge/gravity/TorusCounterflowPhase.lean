import TorusCounterflowRadius

/-! # All phases of a single axial wave belong to a single translation orbit -/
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

theorem align (b : Bool) (z : Labels) :
    ∃ t : ℝ, turn (component 0) t z (low b) = (‖z (low b)‖:ℂ) := by
  let v := z (low b)
  have hv : component 0 (low b) ≠ 0 := by cases b <;> simp [low,component,axis]
  refine ⟨-v.arg / component 0 (low b),?_⟩
  change Complex.exp (↑(-v.arg / component 0 (low b) * component 0 (low b)) * Complex.I)
    * v = (‖v‖:ℂ)
  rw [div_mul_cancel₀ _ hv,Complex.ofReal_neg,neg_mul]
  nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I v]
  rw [mul_left_comm,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]

theorem same_radial (hr : 0 ≤ r) (b : Bool) (z : Labels) :
    ∃ t : ℝ, ∀ i, dist (turn (component 0) t z i) (target r b i) =
      dist ‖z i‖ ‖target r b i‖ := by
  obtain ⟨t,ht⟩ := align b z
  refine ⟨t,fun i => ?_⟩
  by_cases hi : i = low b
  · subst i
    rw [target,if_pos rfl,ht,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
      dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,dist_eq_norm]
  rw [target,if_neg hi,norm_zero,dist_zero_right,dist_zero_right,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),turn,norm_mul,Bargmann.phase_norm,one_mul]

theorem turn_scale (h t : ℝ) (z : Labels) :
    turn (component 0) t (Real.sqrt h • z) = Real.sqrt h • turn (component 0) t z := by
  funext i
  simp only [Pi.smul_apply,turn,mul_smul_comm]

#print axioms align
#print axioms same_radial
#print axioms turn_scale

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow

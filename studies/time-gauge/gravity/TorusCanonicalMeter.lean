import TorusCanonicalSplit

/-! # A time-local detector convention and its physical phase ambiguity. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}


variable (s c : ℝ) (A : Finset Site) (t : ℝ)

/-- Geometric calibration on A, with no free phase or wave angle in its data. -/
abbrev Calibrated (U : Motion) : Prop :=
  Acts U A (fun i => sendA (1/gain s c i) t) (fun i => sendB (1/gain s c i) t)

theorem calibration : ∃ U, Calibrated s c A t U :=
  acts_many A (fun i => 1/gain s c i) t

def meter := Classical.choose (calibration s c A t)

theorem meter_spec : Calibrated s c A t (meter s c A t) :=
  Classical.choose_spec (calibration s c A t)

def spinning := rotate (only A (wave s c t))

theorem spin_spec :
    Acts (spinning s c A t) A (fun i => rotor (wave s c t i)) (fun _ => 0) where
  good := rotate_admissible _
  rows i hi := by
    have h := rotate_row (only A (wave s c t)) i
    unfold spinning
    simpa only [rotor,show only A (wave s c t) i = wave s c t i from if_pos hi] using h
  outside j hj := by
    rcases j with j|⟨i,d⟩
    · exact rotate_shear _ j
    apply rotate_zero
    exact if_neg (fun hi => hj i hi d rfl)

theorem path_spec (hc : c ≠ 0) : Acts (propagate s c A 0 t) A
    (fun i => alpha (gain s c i) t) (fun i => beta (gain s c i) t) :=
  ⟨wave_good ..,fun _ hi => wave_row s hc hi t,fun _ => wave_leaves _ _ _ _ _⟩

theorem frame_factor (hc : c ≠ 0) (hu : Calibrated s c A 0 U) (hv : Calibrated s c A t V) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space,
      propagate s c A 0 t (U x) = z • V (spinning s c A t x) := by
  have h₁ := hu.mul (path_spec s c A t hc)
  have h₂ := (spin_spec s c A t).mul hv
  refine h₁.phase (V := (spinning s c A t).trans V) ?_
  convert h₂ using 1
  · funext i
    simpa only [wave,map_zero,mul_zero,add_zero] using (splitting (gain s c i) t).1
  · funext i
    simpa only [wave,mul_zero,zero_add] using (splitting (gain s c i) t).2

#print axioms calibration
#print axioms meter_spec
#print axioms spin_spec
#print axioms path_spec
#print axioms frame_factor

end ADM.Quantum.Osgood.Quadratic.Canonical

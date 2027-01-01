import VolumeLawCylinders
import HJModes

/-! # Periodic shear profiles and a smooth observable of the metric
Swap the first and last angles when sampling the shear ratio. This leaves
the direction of variation in the outer torus integral and the orbit
coordinate in the inner integral. -/
noncomputable section
namespace ADM.Quantum.Shear
open TorusSpace HJ MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 220000

structure Profile where
  g : ℝ → ℝ
  smooth : ContDiff ℝ ∞ g
  periodic : Function.Periodic g (2*Real.pi)

theorem deriv_periodic (P : Profile) : Function.Periodic (deriv P.g) (2*Real.pi) := by
  intro x
  have h : (fun t => P.g (t+2*Real.pi)) = P.g := funext P.periodic
  rw [← fderiv_deriv,← fderiv_comp_add_right,h,fderiv_deriv]

def slope (P : Profile) : R :=
  ⟨fun x => deriv P.g (x 0),
    (contDiff_infty_iff_deriv.mp P.smooth).2.comp (contDiff_apply ℝ ℝ (0:I)),by
      intro i x
      by_cases h : i = 0 <;> simp [axis,h,deriv_periodic P _]⟩

theorem slope_eval (P : Profile) (x : Point) : eval x (slope P) = deriv P.g (x 0) := rfl

def flipped (x : Point) : Point := ![x 2,x 1,x 0]

theorem flipped_smooth : ContDiff ℝ ∞ flipped := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [flipped] <;> exact contDiff_apply ℝ ℝ _

theorem flipped_period (i : I) (x : Point) :
    flipped (x + (2*Real.pi) • axis i) = flipped x + (2*Real.pi) • axis (![2,1,0] i) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [flipped,axis]

theorem entry_pos (z : Q) (x : Point) : 0 < eval x ((g z).q 0 0) := (admissible z).2.1 _

def sample (z : Q) : R :=
  ⟨fun x => eval (flipped x) ((g z).q 0 2) / eval (flipped x) ((g z).q 0 0),
    ((smooth _).comp flipped_smooth).div ((smooth _).comp flipped_smooth)
      (fun x => (entry_pos z (flipped x)).ne'),by
      intro i x
      simp only [flipped_period,periodic _ (![2,1,0] i) _]⟩

theorem sample_eval (z : Q) (x : Point) :
    eval x (sample z) = eval (flipped x) ((g z).q 0 2) / eval (flipped x) ((g z).q 0 0) := rfl

theorem measurable_sample (x : Point) :
    Measurable[VolumeLaw.cylinders] (fun z => eval x (sample z)) :=
  (VolumeLaw.component_measurable 0 2 (flipped x)).div
    (VolumeLaw.component_measurable 0 0 (flipped x))

#print axioms slope_eval
#print axioms sample_eval
#print axioms measurable_sample
end ADM.Quantum.Shear

import TorusClockLocal
import TorusSignalInteraction

/-! # An interacting continuum clock at every prescribed wave site -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Clock
open Filter Set MeasureTheory
open AntiWick.Infinite (neutral)
open TorusRead (balanced read Ramp window frequency sample)
open scoped InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open AntiWick.Infinite.Signal (left left_unit aligned aligned_orthogonal aligned_unit
  orientation orientation_unit reserve reserve_pos dial fixed)
variable (ha : Window u a) (j : Site)

def launch (g : Fin 5) (j : Site) (t flip : Bool) (c : ℝ) :=
  balanced (left g j t) (aligned g j t flip) (orientation c)

theorem launch_unit (g : Fin 5) (t flip : Bool) :
    ‖launch g j t flip c‖ = 1 :=
  TorusRead.balanced_unit (left_unit g j t) (aligned_unit g j t flip)
    (aligned_orthogonal g j t flip) (orientation_unit c)

theorem witness :
    ∃ (g : Fin 5) (t flip : Bool) (ε : ℝ), 0 < ε ∧
      ∀ m ∈ Ioo (0:ℝ) ε,
        let p := left g j t
        let x := launch g j t flip c
        ‖p‖ = 1 ∧ ‖x‖ = 1 ∧ test (dial b m) ρ ha p x s = 1/2 ∧
        ∃ v : ℝ, 0 < |(-4/c)| * reserve b ρ s j * m ∧
          |(-4/c)| * reserve b ρ s j * m < v ∧
          HasDerivAt (test (dial b m) ρ ha p x) v s ∧
          Calibrated (dial b m) ρ ha p x v := by

  obtain ⟨g,t,flip,ε,hε,h⟩ := fixed b ρ ha j
  refine ⟨g,t,flip,ε,hε,?_⟩
  intro m hm p x
  have hp : ‖p‖ = 1 := left_unit g j t
  have hx : ‖x‖ = 1 := launch_unit j g t flip
  have hr := mul_pos (mul_pos (abs_pos.mpr (div_ne_zero (show (-4:ℝ) ≠ 0 by norm_num)
    u.branch)) (reserve_pos b ρ s j)) hm.1
  have hd := TorusRead.initial_slope hp (aligned_orthogonal g j t flip)
    (continuum (dial b m) ρ ha) (rate (dial b m) c) s (orientation c)
  have he := (h m hm).2
  refine ⟨hp,hx,?_,_,hr,he,hd,calibration _ _ _ hp hx hd (hr.trans he).ne'⟩
  rw [test,TorusRead.read_initial]
  exact TorusRead.balanced_probability hp (aligned_orthogonal g j t flip) _

#print axioms witness

end ADM.Quantum.TorusAtlas.Clip.Clock

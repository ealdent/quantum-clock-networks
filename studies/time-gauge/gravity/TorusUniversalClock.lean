import TorusUniversalTransition

/-! # At every positive Planck constant a four-quantum shear probe resolves log scale -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Universal
open TorusSpace Wheeler Filter Set
open AntiWick.Infinite (AllMode law)
open scoped InnerProductSpace
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Quadrature.Scale (Tiny)
open TorusRead (balanced)
open Clock (test Calibrated calibration)

def Detects (ha : Window u a) (g : Fin 5) :=
  ∃ p q : ↥neutral, Tiny g p ∧ Tiny g q ∧ ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p,q⟫_ℂ = 0 ∧
    ∃ z : ℂ, (z = 1 ∨ z = Complex.I) ∧
      let x := balanced p q z
      ‖x‖ = 1 ∧ test b ρ ha p x s = 1/2 ∧
      ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (test b ρ ha p x) v s ∧ Calibrated b ρ ha p x v

theorem detects (ha : Window u a) (hc : Curved u a) (g : Fin 5) :
    Detects b ρ ha g := by
  obtain ⟨p,q,pt,qt,hp,hq,ho,he⟩ := transition b ρ ha hc g (t:=s)
    (by rw [sub_self,abs_zero]; exact ha.pos.le)
  have P := TorusRead.choose_phase (continuum b ρ ha) (rate b c) s
    (rate_ne b u.branch) hp hq ho he
  exact ⟨p,q,pt,qt,hp,hq,ho,_,P.choice,P.unit,P.initial,_,P.nonzero,P.derivative,
    calibration b ρ ha hp P.unit P.derivative P.nonzero⟩

theorem all_units (u : Atlas s c) :
    ∃ a > 0, ∃ ha : Window u a, ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (g : Fin 5),
      Detects b ρ ha g := by
  obtain ⟨a,h,ha,hc⟩ := curved_exists u
  exact ⟨a,h,ha,fun b ρ => detects b ρ ha hc⟩

#print axioms detects
#print axioms all_units

end ADM.Quantum.TorusAtlas.Clip.Universal

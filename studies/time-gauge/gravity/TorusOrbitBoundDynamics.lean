import TorusOrbitBoundQuantize

/-! # Auxiliary Heisenberg equation on the embedded physical trajectory -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}


def fockPath (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (x : ↥neutral) (t : ℝ) : Fock AllMode :=
  (clockU frame ρ w t x).val

theorem fockPath_deriv (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) {x : ↥neutral} (hx : ‖x‖ ≤ 1) (t : ℝ) :
    HasDerivAt (fockPath frame ρ w x)
      ((-Complex.I / (frame.hbar:ℂ)) • (clockK frame ρ w t).op (fockPath frame ρ w x t)) t := by
  let path := (clock_regular frame ρ w).path
  have e : evolved path frame.hbar x = fun k => clockU frame ρ w k x := funext fun k =>
    congrArg (fun A : ↥neutral ≃ₗᵢ[ℂ] ↥neutral => A x)
      (clock_flow frame ρ w (clock_regular frame ρ w) k)
  have hs := evolved_solves (T:=|t|) path frame.hbar_pos hx
  rw [e] at hs
  exact ((neutral.subtypeL.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t
    (hs.evolution t le_rfl)

def Trial.measure (B : Trial T R) (frame : ScaleTT.Frame)
    (v : ℝ → Fock AllMode) (t : ℝ) : ℝ :=
  expect (B.observation frame t).op (v t)

def Trial.current (B : Trial T R) (frame : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) (w : Window u a) (v : ℝ → Fock AllMode) (t : ℝ) : ℝ :=
  expect ((B.change frame t).op + bracket frame.hbar
    (clockK frame ρ w t).op (B.observation frame t).op) (v t)

theorem Trial.measure_deriv (B : Trial T R) (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) {x : ↥neutral} (hx : ‖x‖ ≤ 1) (ht : |t| ≤ T) :
    HasDerivAt (B.measure frame (fockPath frame ρ w x))
      (B.current frame ρ w (fockPath frame ρ w x) t) t := by
  refine heisenberg (B:=fun l => (B.observation frame l).op)
    (clockK frame ρ w t).toProbe.symmetric (fockPath_deriv frame ρ w hx t)
    (B.deriv frame ht) (C:=B.cap) (Eventually.of_forall fun l => ?_)
  let J := B.observation frame l
  exact AntiWick.Infinite.operator_norm J.value J.measurable
    (fun z => B.size l (frame.unit • (z ∘ embed R)))

#print axioms Trial.measure_deriv
end ADM.Quantum.Osgood

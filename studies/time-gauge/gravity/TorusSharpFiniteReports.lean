import TorusSharpReports

/-! # A common resolution suffices on every localized packet -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

def finiteQ (ha : 0 < a) (ρ : TorusQuantum.Width) (i : Fin 5) : Device :=
  fun h hh => sensorQ ha ρ hh i (resolution a (positionScale ρ h))

def finiteP (ha : 0 < a) (ρ : TorusQuantum.Width) (i : Fin 5) : Device :=
  fun h hh => sensorP ha ρ hh i (resolution a (momentumScale ρ h))

def ReportsAll (ha : 0 < a) (ρ : TorusQuantum.Width) (T : ℝ) (γ : ℝ → Input) (X : State) :=
  ∀ i : Fin 5,
    Reports T (finiteQ ha ρ i) X (fun t => (γ t).2.1.1 i) ∧
    Reports T (finiteP ha ρ i) X (fun t => (γ t).2.2.1 i)

theorem report_all (q : Segment u a T ε γ)
    (hp : Propagates T β ρ w F (label β ρ γ) ψ) :
    ReportsAll w.pos ρ T γ (packetState β ρ w ψ) := by
  intro i
  constructor
  · refine reports_of_meter hp
      (meterAt (half_pos w.pos) (Real.sqrt 2 / ρ.val) i Complex.reCLM)
      ((meter_continuous _ _).comp (Complex.reCLM.continuous.comp (continuous_apply _)))
      (fun t ht => (meter_qp q w.pos β ρ i ht).1) (fun h => 2*positionScale ρ h)
      (by simpa using (kq_zero ρ).const_mul 2) ?_
    intro h hh
    rw [← meter_dilate,show Real.sqrt 2 / ρ.val * Real.sqrt h = positionScale ρ h by
      unfold positionScale; ring]
    exact bridge_Q w.pos ρ hh i
  · refine reports_of_meter hp
      (meterAt (half_pos w.pos) (Real.sqrt 2 * ρ.val) i Complex.imCLM)
      ((meter_continuous _ _).comp (Complex.imCLM.continuous.comp (continuous_apply _)))
      (fun t ht => (meter_qp q w.pos β ρ i ht).2) (fun h => 2*momentumScale ρ h)
      (by simpa using (kp_zero ρ).const_mul 2) ?_
    intro h hh
    rw [← meter_dilate,show Real.sqrt 2 * ρ.val * Real.sqrt h = momentumScale ρ h by
      unfold momentumScale; ring]
    exact bridge_P w.pos ρ hh i

theorem localized_reports (q : Segment u a T ε γ)
    (hc : Corresponds w T ε γ) (hp : Localized (label β ρ γ 0) ψ) :
    ReportsAll w.pos ρ T γ (packetState β ρ w ψ) := by
  obtain ⟨_,_,he⟩ := hc β ρ
  exact report_all q (he ψ hp)
#print axioms report_all
#print axioms localized_reports

end ADM.Quantum.Sharp.Free

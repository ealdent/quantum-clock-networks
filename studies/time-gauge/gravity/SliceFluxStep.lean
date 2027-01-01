import SliceFluxMaskDetect

/-! # Two successive unit normal updates with a fixed displacement prescription -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
/-- A graph with an ordinary detector density. -/
abbrev Rig := R × Data

def stepV (c : ℝ) (T : R) := velocity T (reciprocalScale c T) 1 0

def stepHeight (c : ℝ) (T : R) (s : ℝ) := deformHeight T (reciprocalScale c T) 1 s

def step (c : ℝ) (a : Rig) (s : ℝ) : Rig :=
  (stepHeight c a.1 s, pushDensity (stepV c a.1) a.2 s)

theorem step_zero (c : ℝ) (a : Rig) : step c a 0 = a := by
  rw [step,stepHeight,deformHeight,_root_.zero_smul,add_zero,pushDensity_zero]

theorem constant_lapse (V : Vec R) (s : ℝ) : pushScalar V 1 s = 1 := by
  apply eval_ext
  intro x
  change eval (mark (undo V s) x) 1 = _
  rw [map_one,map_one]

theorem zero_shift (V : Vec R) (s : ℝ) : pushVector V 0 s = 0 := by
  funext i
  apply eval_ext
  intro x
  change eval (mark (undo V s) x) ((0 : Vec R) i + s • adv 0 (V i)) = _
  simp [adv]

def run {E : Type} (f : R → Data → E) (a : Rig) := f a.1 a.2

theorem run_twice {E : Type} (f : R → Data → E) (c : ℝ) (T : R) (F : Data) :
    (fun s t => run f (step c (step c (T,F) s) t)) =
      carryTwice f c T 1 1 0 0 F := by
  funext s t
  simp only [carryTwice,constant_lapse,zero_shift,run,step,stepHeight,stepV,carry]
#print axioms step_zero
#print axioms constant_lapse
#print axioms zero_shift
#print axioms run_twice

end ADM.Slice.GraphFlux.ProperNormal

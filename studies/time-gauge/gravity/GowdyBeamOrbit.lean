import GowdyBeamEffect

/-! # Characteristic functions of the exact translated classical labels -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


def center (n : ℕ) (r : ℝ) (t : Time) (i : ℕ) (θ : ℝ) :=
  Label.rot (freq i * θ) (Label.transfer (matrix t i) ((data n r).val i))

def radius (t : Time) (i : ℕ) (v : Label) :=
  Real.sqrt (size (Label.transfer (matrix t i).adj v))

def probePhase (n : ℕ) (r : ℝ) (t : Time) (i : ℕ) (v : Label) (θ : ℝ) :=
  Label.symp v (center n r t i θ)

theorem probe_cont (n : ℕ) (r : ℝ) (t : Time) (i : ℕ) (v : Label) :
    Continuous (probePhase n r t i v) := by
  unfold probePhase center Label.symp Label.rot
  dsimp
  fun_prop

theorem orbit_error (n : ℕ) (r : ℝ) (t : Time) (i : ℕ) (v : Label) (θ : ℝ) :
    ‖Local i v (orbit n r t θ) - phase (probePhase n r t i v θ) • orbit n r t θ‖ ≤
      radius t i v := by
  rw [orbit,shift,input,rotate_gen,probePhase,center,Label.rot_transfer]
  exact evolving_error t _ i v

theorem single_signal (n : ℕ) (r : ℝ) (t : Time) (i : ℕ) (v : Label) :
    weight n r * ‖signal (Local i v) (flying n r t) -
      mean (fun θ => phase (probePhase n r t i v θ))‖ ≤ radius t i v*circumference :=
  signal_estimate _ _ (by have := probe_cont n r t i v; unfold phase; fun_prop)
    (orbit_error n r t i v)

def interferometer (i j : ℕ) (v w : Label) : Op Sector :=
  (Local i v).trans (Local j w)

theorem joint_error (n : ℕ) (r : ℝ) (t : Time) (i j : ℕ) (v w : Label) (θ : ℝ) :
    ‖interferometer i j v w (orbit n r t θ) -
      phase (probePhase n r t i v θ + probePhase n r t j w θ) • orbit n r t θ‖ ≤
      radius t i v + radius t j w := by
  let x := orbit n r t θ
  let c := phase (probePhase n r t i v θ)
  let d := phase (probePhase n r t j w θ)
  rw [phase_add,←smul_smul,interferometer,LinearIsometryEquiv.trans_apply]
  rw [←sub_add_sub_cancel _ (c • Local j w x)]
  apply le_trans (norm_add_le _ _)
  apply add_le_add
  · rw [←map_smul,←map_sub,LinearIsometryEquiv.norm_map]
    exact orbit_error n r t i v θ
  rw [←smul_sub,norm_smul,show ‖c‖ = 1 from phase_norm _,one_mul]
  exact orbit_error n r t j w θ

theorem joint_signal (n : ℕ) (r : ℝ) (t : Time) (i j : ℕ) (v w : Label) :
    weight n r * ‖signal (interferometer i j v w) (flying n r t) -
      mean (fun θ => phase (probePhase n r t i v θ + probePhase n r t j w θ))‖ ≤
      (radius t i v+radius t j w)*circumference := by
  refine signal_estimate _ _ ?_ (joint_error n r t i j v w)
  exact (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp ((probe_cont n r t i v).add (probe_cont n r t j w))).mul
      continuous_const))

#print axioms single_signal
#print axioms joint_signal

end ADM.Gowdy.Beam

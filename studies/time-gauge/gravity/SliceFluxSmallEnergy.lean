import SliceFluxJointMean

/-! # The flux of the rescaled remainder tends to zero -/
noncomputable section
namespace ADM.Slice.GraphFlux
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
def JointRows (F : ℝ → Data) : Prop :=
  ∀ i : Tidal.Slot, JointAt fun s => slot (F s) i

variable {F G : ℝ → Data} {U : ℝ → R} {M : R}

theorem Vanishes.scaled (hf : Vanishes F) : JointRows (fun s : ℝ => s⁻¹ • F s) := by
  intro i
  have e : (fun s : ℝ => slot (s⁻¹ • F s) i) = (secant (fun s => slot (F s) i) (slot 0 i)) := by
    funext s
    rw [secant,hf.at_zero]
    split
    · subst s; simp only [inv_zero,_root_.zero_smul]
    · cases i <;> simp [slot]
  rw [e]
  exact (hf.rows i).base

theorem JointRows.dot_op (h : JointRows F) (k : JointRows G) :
    JointAt (fun s => dot (F s) (G s)) := by
  have he (A B : ℝ → Tensor R) (ha : ∀ j l, JointAt fun s => A s j l)
      (hb : ∀ j l, JointAt fun s => B s j l) :
      JointAt (fun s => pair (A s) (B s)) := by
    unfold pair
    refine JointAt.sum _ ?_
    intro j
    refine JointAt.sum _ ?_
    intro l
    exact (ha j l).mul (hb j l)
  exact (he (fun s => (F s).1) (fun s => (G s).1) (fun j l => h (.E j l)) (fun j l => k (.E j l))).add
    (he (fun s => (F s).2) (fun s => (G s).2) (fun j l => h (.B j l)) (fun j l => k (.B j l)))

theorem Vanishes.energy (hf : Vanishes F) (hu : JetVariation U M) :
    Tendsto (fun s : ℝ => flux (U s) (s⁻¹ • F s) (s⁻¹ • F s)) (𝓝 0) (𝓝 0) := by
  have he := ((hf.gated hu).scaled.dot_op hf.scaled).mean.tendsto
  have e (s : ℝ) : gate (U s) (s⁻¹ • F s) = s⁻¹ • gate (U s) (F s) :=
    map_smul ((gate (U s)).restrictScalars ℝ) s⁻¹ (F s)
  simp only [flux,density_gate,e]
  simpa only [inv_zero,_root_.zero_smul,show dot 0 0 = 0 by simp [dot,pair],map_zero] using he
#print axioms Vanishes.scaled
#print axioms JointRows.dot_op
#print axioms Vanishes.energy

end ADM.Slice.GraphFlux

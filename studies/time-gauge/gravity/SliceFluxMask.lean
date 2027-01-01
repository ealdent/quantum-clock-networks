import SliceFluxCarryTwice
import SliceFluxPatchCut

/-! # A fixed countable family of smooth nonnegative local detectors -/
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
/-- Reciprocal integers for both physical displacements and mask size. -/
def amount (n : ℕ) := 1 / ((n:ℝ) + 1)

theorem amount_pos (n : ℕ) : 0 < amount n := by unfold amount; positivity

theorem amount_zero : Tendsto amount atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

abbrev Center := I → ℚ

def liftCenter (q : Center) : Point := fun i => q i

theorem center_dense : DenseRange liftCenter :=
  DenseRange.piMap (X:=fun _ : I => ℚ) (Y:=fun _ => ℝ)
    (f:=fun _ => Rat.cast) (fun _ => Rat.denseRange_cast)

def mask (q : Center) (n : ℕ) := Patch.taper (liftCenter q) (amount n)

theorem mask_mem (q : Center) (n : ℕ) (x : Point) :
    eval x (mask q n) ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem mask_center (q : Center) (n : ℕ) : eval (liftCenter q) (mask q n) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [Patch.gauge_self]
  norm_num

theorem mask_off (q : Center) (n : ℕ) (x : Point)
    (h : amount n ≤ eval x (Patch.gauge (liftCenter q))) : eval x (mask q n) = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply sub_nonpos.mpr
  rw [le_div_iff₀ (amount_pos _)]
  linarith [amount_pos n]
#print axioms amount_pos
#print axioms amount_zero
#print axioms center_dense
#print axioms mask_mem
#print axioms mask_center
#print axioms mask_off

end ADM.Slice.GraphFlux.ProperNormal

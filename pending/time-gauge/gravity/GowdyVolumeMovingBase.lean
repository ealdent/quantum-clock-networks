import GowdyVolumeGraphPhysical

/-! # The moving-coordinate regulator

At fixed log area b the old coordinate is the new coordinate plus b.
Only its differences enter as a bare field. Its two exponential weights
therefore acquire reciprocal factors. This defines a choice of regulator
in the new coordinate before quantization.
-/
noncomputable section
namespace ADM.Gowdy.VolumeMoving
open VolumeGraph (fixed spacing spacing_pos square square_sa square_inner square_smul diff)
open VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : VolumeGraph.Lattice N E)

private theorem scale_turn (a : ℝ) (x : E) : A.turn (a • x) = a • A.turn x := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

def adjust (b : ℝ) : VolumeGraph.Lattice N E :=
  { A with
    up := fun i => Real.exp b • A.up i
    down := fun i => Real.exp (-b) • A.down i
    up_down := by
      intro i x
      rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
        ← Complex.coe_smul (Real.exp (-b)),map_smul,Complex.coe_smul,A.up_down,
        smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
    up_turn := by
      intro i x
      rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,scale_turn,A.up_turn]
    down_turn := by
      intro i x
      rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,scale_turn,A.down_turn] }

theorem adjust_zero : adjust A 0 = A := by
  simp [adjust]

theorem adjust_fixed (b : ℝ) : fixed (adjust A b) = fixed A := rfl

def kinetic (i : ZMod N) := square (A.p i) + square (A.down i * A.M i)

def potential (i : ZMod N) := square (diff A.q i) + square (A.up i * diff A.ψ i)

def T := (2*Real.pi*spacing N) • ∑ i, kinetic A i

def V := (2*Real.pi*spacing N) • ∑ i, potential A i

def C (b : ℝ) := VolumeGraph.C (adjust A b) b

theorem cell_adjust (b : ℝ) (i : ZMod N) :
    VolumeGraph.cell (adjust A b) b i = kinetic A i + Real.exp b ^ 2 • potential A i := by
  change square (A.p i) + square ((Real.exp b • A.up i) * diff A.ψ i) +
    Real.exp b ^ 2 • (square (diff A.q i) + square ((Real.exp (-b) • A.down i) * A.M i)) = _
  rw [smul_mul_assoc,smul_mul_assoc,square_smul,square_smul,smul_add,smul_smul,
    ← mul_pow,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_pow,one_smul,
    kinetic,potential,smul_add]
  abel

theorem C_split (b : ℝ) : C A b = T A + Real.exp b ^ 2 • V A := by
  simp only [C,VolumeGraph.C,cell_adjust,Finset.sum_add_distrib,← Finset.smul_sum,T,V,smul_add]
  rw [smul_comm (2*Real.pi*spacing N)]

theorem C_zero : C A 0 = VolumeGraph.C A 0 := by rw [C,adjust_zero]

theorem C_cont : Continuous (C A) := by
  rw [funext (C_split A)]
  exact continuous_const.add ((Real.continuous_exp.pow 2).smul continuous_const)

theorem C_sa (b : ℝ) : IsSelfAdjoint (C A b) := VolumeGraph.C_sa (adjust A b) b

theorem C_pos (b : ℝ) (x : E) : 0 ≤ (⟪x,C A b x⟫_ℂ).re := VolumeGraph.C_pos (adjust A b) b x

theorem C_turn (b : ℝ) (x : E) : A.turn (C A b x) = C A b (A.turn x) :=
  VolumeGraph.C_turn (adjust A b) b x

theorem C_fixed (b : ℝ) (x : E) (hx : x ∈ fixed A) : C A b x ∈ fixed A :=
  VolumeGraph.C_fixed (adjust A b) b x hx


#print axioms adjust
#print axioms adjust_zero
#print axioms adjust_fixed
#print axioms kinetic
#print axioms potential
#print axioms T
#print axioms V
#print axioms C
#print axioms cell_adjust
#print axioms C_split
#print axioms C_zero
#print axioms C_cont
#print axioms C_sa
#print axioms C_pos
#print axioms C_turn
#print axioms C_fixed
end ADM.Gowdy.VolumeMoving

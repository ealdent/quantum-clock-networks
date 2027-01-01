import GowdyVolumeGraphBase

/-! # Four local squares and the two integrated operators
The difference at i uses the edge from i to i+1. The operator products
keep the weight to the left of the second-wave field or momentum.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {N : ℕ} [NeZero N] (A : Lattice N E)

theorem spacing_cover (N : ℕ) [NeZero N] :
    spacing N * (Fintype.card (ZMod N) : ℝ) = 2*Real.pi := by
  have h := NeZero.pos N
  rw [ZMod.card,spacing,div_mul_cancel₀ _ (by positivity)]

def diff (F : ZMod N → E →L[ℂ] E) (i : ZMod N) :=
  (spacing N)⁻¹ • (F (i+1) - F i)

def square (B : E →L[ℂ] E) := star B * B

def staticPart (i : ZMod N) :=
  square (A.p i) + square (A.up i * diff A.ψ i)

def movingPart (i : ZMod N) :=
  square (diff A.q i) + square (A.down i * A.M i)

def cell (b : ℝ) (i : ZMod N) :=
  staticPart A i + Real.exp b ^ 2 • movingPart A i

def P := spacing N • ∑ i, A.p i

def C (b : ℝ) := (2*Real.pi*spacing N) • ∑ i, cell A b i

theorem square_sa (B : E →L[ℂ] E) : IsSelfAdjoint (square B) := by
  change star (star B * B) = _
  rw [star_mul,star_star]
  rfl

theorem square_smul (c : ℝ) (B : E →L[ℂ] E) : square (c • B) = c^2 • square B := by
  rw [square,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,sq]
  rfl

theorem cell_squares (b : ℝ) (i : ZMod N) :
    cell A b i = square (A.p i) + square (Real.exp b • diff A.q i) +
      square (Real.exp b • (A.down i * A.M i)) + square (A.up i * diff A.ψ i) := by
  rw [cell,staticPart,movingPart,smul_add,square_smul,square_smul]
  abel

theorem cell_sa (b : ℝ) (i : ZMod N) : IsSelfAdjoint (cell A b i) := by
  rw [cell_squares]
  apply IsSelfAdjoint.add
  · apply IsSelfAdjoint.add
    · apply IsSelfAdjoint.add <;> apply square_sa
    · apply square_sa
  · apply square_sa

private theorem sum_sa (F : ZMod N → E →L[ℂ] E) (h : ∀ i, IsSelfAdjoint (F i)) :
    IsSelfAdjoint (∑ i, F i) := by
  change star (∑ i, F i) = _
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => h i

theorem P_sa : IsSelfAdjoint (P A) :=
  IsSelfAdjoint.smul (show IsSelfAdjoint (spacing N) from rfl) (sum_sa A.p A.p_sa)

theorem C_sa (b : ℝ) : IsSelfAdjoint (C A b) :=
  IsSelfAdjoint.smul (show IsSelfAdjoint (2*Real.pi*spacing N) from rfl)
    (sum_sa (cell A b) (cell_sa A b))

theorem C_split (b : ℝ) :
    C A b = (2*Real.pi*spacing N) • (∑ i, staticPart A i) +
      (Real.exp b)^2 • ((2*Real.pi*spacing N) • ∑ i, movingPart A i) := by
  simp only [C,cell,Finset.sum_add_distrib,← Finset.smul_sum,smul_add]
  rw [smul_comm (2*Real.pi*spacing N)]

theorem C_cont : Continuous (C A) := by
  simp_rw [funext (C_split A)]
  exact continuous_const.add ((Real.continuous_exp.pow 2).smul continuous_const)

#print axioms spacing_cover
#print axioms diff
#print axioms square
#print axioms staticPart
#print axioms movingPart
#print axioms cell
#print axioms P
#print axioms C
#print axioms square_sa
#print axioms square_smul
#print axioms cell_squares
#print axioms cell_sa
#print axioms P_sa
#print axioms C_sa
#print axioms C_split
#print axioms C_cont

end ADM.Gowdy.VolumeGraph

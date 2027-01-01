import SliceFluxPencil

/-! # The spacelike surface matrix has a local smooth inverse -/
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
/-- Division by the normal symbol stays inside the smooth periodic
    algebra. The only scalar inverse is the spacelike margin. -/
def margin {T : R} (h : Spacelike T) : R :=
  reciprocal (1 - mag (normal T)) (by
    intro x
    rw [map_sub,map_one]
    exact (sub_pos.mpr (h x)).ne')

theorem margin_exact {T : R} (h : Spacelike T) : (1 - mag (normal T))*margin h = 1 :=
  mul_reciprocal _ _

def solve {T : R} (h : Spacelike T) (F : Data) :=
  F + margin h • (pencil (normal T) F + pencil (normal T) (pencil (normal T) F))


private theorem inverse_cubic {S E : Type} [CommRing S] [AddCommGroup E] [Module S E]
    (L : Module.End S E) (u b : S) (hb : (1-u)*b = 1) (F : E)
    (hp : L (L (L F)) = u • L F) :
    F + b • (L F + L (L F)) - L (F + b • (L F + L (L F))) = F := by
  rw [map_add,map_smul,map_add,hp]
  have h₀ : b • L F - b • (u • L F) = L F := by
    rw [sub_mul,one_mul] at hb
    rw [smul_smul,mul_comm,← sub_smul,hb,one_smul]
  rw [smul_add,smul_add]
  rw [show ∀ A B D X G : E, A + (B+D) - (X + (D + G)) = A + ((B-G) - X) from
    fun A B D X G => by abel,h₀,sub_self,add_zero]

theorem gate_solve {T : R} (h : Spacelike T) (F : Data) :
    gate T (solve h F) = F :=
  inverse_cubic (pencil (normal T)) _ _ (margin_exact h) F (pencil_cube _ _)

#print axioms margin_exact
#print axioms gate_solve

end ADM.Slice.GraphFlux

import SliceFluxCross

/-! # The symmetric hyperbolic symbol acting on real graph data -/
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
def pencil (v : Vec R) : Module.End R Data where
  toFun F := (-cross v F.2,cross v F.1)
  map_add' F G := by simp [cross_add,add_comm]
  map_smul' z F := by simp [cross_mul]

theorem pencil_apply (v : Vec R) (F : Data) :
    pencil v F = (-cross v F.2,cross v F.1) := rfl

theorem pencil_sym (v : Vec R) (F G : Data) :
    dot (pencil v F) G = dot F (pencil v G) := by
  have hn (A B : Tensor R) : pair (-A) B = -pair A B := by
    rw [pair_comm,← zero_sub A,pair_sub,pair_zero,zero_sub,pair_comm]
  simp only [dot,pencil_apply,hn,cross_skew,neg_neg]
  rw [pair_comm F.1 (-cross v G.2),hn,add_comm,pair_comm F.1]

theorem pencil_cube (v : Vec R) (F : Data) :
    pencil v (pencil v (pencil v F)) = mag v • pencil v F := by
  have hn (A : Tensor R) : cross v (-A) = -cross v A := by
    apply eq_neg_of_add_eq_zero_left
    rw [← cross_add,neg_add_cancel]
    funext i j
    fin_cases i <;> simp [cross]
  simp only [pencil_apply,hn,neg_neg,cross_cube,Prod.smul_mk,smul_neg]

def gate (T : R) : Module.End R Data := LinearMap.id - pencil (normal T)
theorem gate_apply (T : R) (F : Data) : gate T F = F - pencil (normal T) F := rfl

#print axioms pencil_apply
#print axioms pencil_sym
#print axioms pencil_cube
#print axioms gate_apply

end ADM.Slice.GraphFlux

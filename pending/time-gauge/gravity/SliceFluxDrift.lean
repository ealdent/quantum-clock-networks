import SliceFluxDivergence

/-! # Antisymmetrized motion of marked detector densities -/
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
theorem drag_sub (X Y : Vec R) (F : Data) :
    drag (X-Y) F = drag X F - drag Y F := by
  have e (i : I) : (X-Y) i • F = X i • F - Y i • F := _root_.sub_smul (X i) (Y i) F
  simp only [drag,e,map_sub,Finset.sum_sub_distrib]
  abel

theorem drag_add (X Y : Vec R) (F : Data) :
    drag (X+Y) F = drag X F + drag Y F := by
  simp only [drag,Pi.add_apply,add_smul,map_add,Finset.sum_add_distrib]
  abel

theorem drag_bracket (X Y : Vec R) (F : Data) :
    drag Y (drag X F) - drag X (drag Y F) = drag (flowBracket X Y) F := by
  rw [drag_twice,drag_twice Y X,secondDivergence_sym X Y,add_sub_add_left_eq_sub]
  exact (drag_sub (fun j => ∑ i, X i * chart.d i (Y j))
    (fun j => ∑ i, Y i * chart.d i (X j)) F).symm

def dragMixed (X Y Z : Vec R) (F : Data) : Data :=
  drag Z F + drag Y (drag X F)

theorem dragMixed_sub (X Y U V : Vec R) (F : Data) :
    dragMixed X Y U F - dragMixed Y X V F =
      drag (U-V+flowBracket X Y) F := by
  rw [dragMixed,dragMixed,drag_add,drag_sub,← drag_bracket]
  abel
#print axioms drag_sub
#print axioms drag_add
#print axioms drag_bracket
#print axioms dragMixed_sub

end ADM.Slice.GraphFlux

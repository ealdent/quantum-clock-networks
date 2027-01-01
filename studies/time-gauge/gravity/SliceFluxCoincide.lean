import SliceFluxGerm

/-! # The flux integrand only uses the local first jet -/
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
variable {U : R} {x : Point} {F G A B : Data}

theorem eval_cross {P Q : Tensor R} {v u : Vec R}
    (hp : ∀ j k, eval x (P j k) = eval x (Q j k))
    (hv : ∀ i, eval x (v i) = eval x (u i)) (j k : I) :
    eval x (cross v P j k) = eval x (cross u Q j k) := by
  fin_cases j <;> simp [cross,hp,hv]

theorem Same.value (h : Same x T U) : eval x T = eval x U :=
  Filter.EventuallyEq.eq_of_nhds h

theorem gate_at (h : Same x T U) (e : EqAt F G x) :
    EqAt (gate T F) (gate U G) x := by
  have hn : ∀ i, eval x (normal T i) = eval x (normal U i) := h.slope_eq
  constructor <;> intro j k <;>
    simp only [gate_apply,Prod.fst_sub,Prod.snd_sub,pencil_apply,Pi.sub_apply,
      Pi.neg_apply,map_sub,map_neg,eval_cross e.1 hn,eval_cross e.2 hn,e.1,e.2]

theorem density_at (h : Same x T U) (e : EqAt F G x) (d : EqAt A B x) :
    eval x (density T F A) = eval x (density U G B) := by
  have hu := gate_at h e
  simp only [density_gate,dot,pair,map_add,map_sum,map_mul,hu.1,hu.2,d.1,d.2]

theorem ZeroAt.density_zero (hz : ZeroAt F x) (T : R) (G : Data) :
    eval x (density T G F) = 0 := by
  simp [density_gate,dot,pair,hz.1,hz.2]

theorem ZeroAt.zero_density (hz : ZeroAt F x) (T : R) (G : Data) :
    eval x (density T F G) = 0 := by
  rw [parity,hz.density_zero]

#print axioms eval_cross
#print axioms Same.value
#print axioms gate_at
#print axioms density_at
#print axioms ZeroAt.density_zero
#print axioms ZeroAt.zero_density

end ADM.Slice.GraphFlux

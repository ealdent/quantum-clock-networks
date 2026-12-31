import SliceFluxDecay
import DeSitterFlowLattice

/-! # The lattice cost of both gravitational polarizations and both quadratures -/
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
def ν (i : Index) := freq i.1.val.1

def tuple (m : Label) : HJ.Flow.DeSitter.Label :=
  (⟨(m.val.1 0,m.val.1 1,m.val.1 2),by
     intro h
     apply m.property
     change (m.val.1 0,m.val.1 1,m.val.1 2) = ((0:ℤ),0,0) at h
     simp only [Prod.mk.injEq] at h
     funext i
     fin_cases i <;> simp [h.1,h.2.1,h.2.2]⟩,m.val.2)

theorem inject_tuple : Function.Injective tuple := by
  intro m n h
  simp only [tuple,Prod.mk.injEq,Subtype.mk.injEq] at h
  apply Subtype.ext
  refine Prod.ext ?_ h.2
  funext i
  fin_cases i
  · exact h.1.1
  · exact h.1.2.1
  · exact h.1.2.2

theorem tuple_freq (m : Label) : HJ.Flow.DeSitter.freq (tuple m) = freq m.val.1 := by
  simp only [HJ.Flow.DeSitter.freq,HJ.Flow.DeSitter.lengthSq,tuple,
    freq,LatticeTT.freqSq,Fin.sum_univ_three,add_assoc]

theorem ν_floor (i : Index) : 1 ≤ ν i := by
  rw [ν,← tuple_freq]
  exact HJ.Flow.DeSitter.freq_ge _

theorem ν_pos (i : Index) : 0 < ν i := zero_lt_one.trans_le (ν_floor i)

theorem fourth : Summable (fun i : Index => 1 / ν i ^ 4) := by
  have h : Summable (fun m : Label => 1 / freq m.val.1 ^ 4) := by
    refine (HJ.Flow.DeSitter.fourth_sum.comp_injective inject_tuple).congr fun m => ?_
    simp [tuple_freq]
  refine (h.mul_of_nonneg (hasSum_fintype (fun _ : Bool => (1:ℝ))).summable
    (fun _ => by positivity) (fun _ => zero_le_one)).congr fun i => ?_
  simp [ν]

theorem coord (p : Lattice) (j : I) : |(p j:ℝ)| ≤ freq p := by
  rw [freq,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f:=fun i => (p i:ℝ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

#print axioms inject_tuple
#print axioms tuple_freq
#print axioms ν_floor
#print axioms ν_pos
#print axioms fourth
#print axioms coord

end ADM.Slice.GraphFlux

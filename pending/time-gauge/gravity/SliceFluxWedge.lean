import SliceFluxCreator

/-! # The skew Fock product is exactly twice the classical response times i -/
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
def wedge (a b : Index → ℝ) (m : Label) :=
  2 * (twist a (m,false) * b (m,false)) +
  2 * (twist a (m,true) * b (m,true))

theorem wedge_phase (a b : Index → ℝ) (m : Label) :
    conj (phasor a m) * phasor b m - conj (phasor b m) * phasor a m =
      (2 * Complex.I) * (wedge a b m:ℂ) := by
  apply Complex.ext
  · simp [phasor]
    ring
  · simp [phasor,wedge,twist,ν,-Complex.ofReal_pow]
    linear_combination 8 * (a (m,false) * b (m,true) - a (m,true) * b (m,false)) *
      weight_sq m

theorem wedge_sum (h : Spacelike T) (U : R) (F G : Data) :
    HasSum (wedge (fun j => coefficient T j F) (fun j => coefficient U j G))
      (flux U (response h U F) G) := by
  refine (response_sum h U F G).prod_fiberwise fun m => ?_
  convert hasSum_fintype (fun b => 2 * (twist (fun j => coefficient T j F) (m,b) *
    coefficient U (m,b) G)) using 1
  simp [wedge,add_comm]

theorem creator_skew (h : Spacelike T) (U : R) (F G : Data) :
    HasSum (fun k => conj (creator T F k) * creator U G k -
      conj (creator U G k) * creator T F k)
      (2 * Complex.I * (flux U (response h U F) G : ℂ)) := by
  let f (k : Tidal.Fock.Mode) :=
    conj (creator T F k) * creator U G k - conj (creator U G k) * creator T F k
  refine (Subtype.val_injective (p:=fun k : Tidal.Fock.Mode => k.1 ≠ 0) |>.hasSum_iff
    (f:=f) (fun k hk => ?_)).mp ?_
  · have hz : k.1 = 0 := Classical.byContradiction fun hn => hk ⟨⟨k,hn⟩,rfl⟩
    simp [f,creator,hz]
  refine ((Complex.hasSum_ofReal.mpr (wedge_sum h U F G)).mul_left _).congr_fun fun m => ?_
  simp only [Function.comp_def,f,creator_val,wedge_phase]

#print axioms wedge_phase
#print axioms wedge_sum
#print axioms creator_skew

end ADM.Slice.GraphFlux

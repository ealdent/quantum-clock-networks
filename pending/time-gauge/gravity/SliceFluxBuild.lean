import SliceFluxAverage

/-! # Construct the full pair of tidal tensors on a new graph -/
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
def mode (i : Index) := plane i.1.val.1 i.1.val.2

theorem entry_bound (A : Tensor ℝ) (j k : I) :
    (A j k)^2 ≤ pair A A := by
  have h (a b : I) : 0 ≤ A a b * A a b := mul_self_nonneg _
  rw [sq]
  exact (Finset.single_le_sum (f:=fun b => A j b * A j b) (fun b _ => h j b)
    (Finset.mem_univ k)).trans (Finset.single_le_sum (f:=fun a => ∑ b, A a b * A a b)
      (fun a _ => Finset.sum_nonneg (fun b _ => h a b)) (Finset.mem_univ j))

theorem mode_bound (i : Index) (j k : I) :
    |(mode i).1 j k| ≤ 2 ∧ |(mode i).2 j k| ≤ 2 := by
  have he : energy (mode i) (mode i) = 4 := by
    rw [mode,energy_plane i.1.property,if_pos rfl]
  unfold energy at he
  have hu := entry_bound (mode i).1 j k
  have hv := entry_bound (mode i).2 j k
  constructor
  · nlinarith [sq_nonneg ((mode i).2 j k),sq_abs ((mode i).1 j k)]
  · nlinarith [sq_nonneg ((mode i).1 j k),sq_abs ((mode i).2 j k)]

variable {a : Index → ℝ}

def build (T : R) (h : Rapid a) : Data :=
  (fun j k => series T (h.bound (fun i => (mode_bound i j k).1)),
   fun j k => series T (h.bound (fun i => (mode_bound i j k).2)))

theorem wave_eq (T : R) (i : Index) :
    wave T i = times (mode i) (osc T i) := rfl

#print axioms entry_bound
#print axioms mode_bound
#print axioms wave_eq

end ADM.Slice.GraphFlux

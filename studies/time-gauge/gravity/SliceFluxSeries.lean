import SliceFluxSpacetime
import LatticeExactReal

/-! # Restriction of the smooth spacetime sum to any time graph -/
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
variable {a : Index → ℝ}

def osc (T : R) (i : Index) := C T (ν i) i.1.val.1 (offset i.2)

def series (T : R) (h : Rapid a) : R :=
  ⟨fun x => ∑' i, eval x (a i • osc T i),
    by
      have eq : (fun x => ∑' i, eval x (a i • osc T i)) =
          (fun y : Joint => ∑' i, (trig a i ∘ ray i) y) ∘ fun x => (eval x T,x) := by
        funext x
        apply tsum_congr
        intro i
        rw [map_smul]; rfl
      rw [eq]
      exact (spacetime h).comp ((smooth T).prodMk contDiff_id),
    fun j x => tsum_congr fun i => periodic (a i • osc T i) j x⟩

theorem osc_bound (T : R) (i : Index) (u : ℝ) (x : Point) :
    |eval x (u • osc T i)| ≤ |u| := by
  rw [map_smul,smul_eq_mul,abs_mul,osc,C_eval]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem series_at (T : R) (h : Rapid a) (x : Point) :
    HasSum (fun i => eval x (a i • osc T i)) (eval x (series T h)) :=
  (h.absolute.of_norm_bounded fun i => osc_bound T i (a i) x).hasSum

#print axioms osc_bound
#print axioms series_at

end ADM.Slice.GraphFlux

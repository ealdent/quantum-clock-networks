import SliceFluxWeight
import SliceFluxInverse

/-! # A sum of squares on all spacelike graphs -/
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
theorem complete_square (T : R) (F : Data) :
    density T F F =
      pair (F.2-cross (normal T) F.1) (F.2-cross (normal T) F.1) +
      (1-mag (normal T))*pair F.1 F.1 +
      ∑ j, (∑ i, normal T i * F.1 i j)^2 := by
  let v := normal T
  have he : pair (-cross v F.2) F.1 = pair (cross v F.1) F.2 := by
    rw [pair_comm,← zero_sub,pair_sub,pair_zero,zero_sub,← cross_skew]
  have hs := cross_square v F.1
  rw [density_gate,gate_apply,dot_sub,dot,dot,pencil_apply]
  change pair F.1 F.1 + pair F.2 F.2 - (pair (-cross v F.2) F.1 + pair (cross v F.1) F.2) =
    pair (F.2-cross v F.1) (F.2-cross v F.1) + (1-mag v)*pair F.1 F.1 + _
  rw [he,pair_sub,pair_comm (F.2-cross v F.1) F.2,pair_sub,pair_comm (F.2-cross v F.1),pair_sub,
    pair_comm F.2 (cross v F.1)]
  rw [sub_mul,one_mul,← hs]
  abel

theorem pair_pos (A : Tensor R) (x : Point) : 0 ≤ eval x (pair A A) := by
  simp only [pair,map_sum,map_mul]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem density_nonneg (h : Spacelike T) (F : Data) (x : Point) :
    0 ≤ eval x (density T F F) := by
  rw [complete_square,map_add,map_add,map_mul,map_sub,map_one]
  refine add_nonneg (add_nonneg (pair_pos ..)
    (mul_nonneg (sub_nonneg.mpr (h x).le) (pair_pos ..))) ?_
  simp only [map_sum,map_pow]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem flux_nonneg (h : Spacelike T) (F : Data) : 0 ≤ flux T F F := by
  by_contra! hn
  unfold flux at hn
  let k := -avg (density T F F)/2
  have h₁ := avg_pos (k • (1:R) + density T F F) (fun x => by
    rw [map_add,map_smul,map_one,smul_eq_mul,mul_one]
    unfold k
    linarith only [hn,density_nonneg h F x])
  rw [map_add,map_smul,avg_one,smul_eq_mul,mul_one] at h₁
  unfold k at h₁
  linarith only [h₁,hn]

#print axioms complete_square
#print axioms pair_pos
#print axioms density_nonneg
#print axioms flux_nonneg

end ADM.Slice.GraphFlux

import SliceFluxFlatTrace

/-! # Both signs of a nonzero wavevector are essential for the cancellation -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff Real
open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_neg freq_pos freq_sq orthogonalPartner
  mean_product phase_quarter d_sine d_cosine)
open Quantum.LocalHessian (sine cosine sine_eval cosine_eval phase)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
namespace Flat

variable {p : Lattice}

def label (hp : p ≠ 0) (d : Fin 2) : Label := ⟨(p,d),hp⟩

private theorem inj (hp : p ≠ 0) : Function.Injective (label hp) :=
  fun _ _ h => congrArg (fun m : Label => m.val.2) h

theorem signed_sum (s : ℝ) (F : Data) (b : Bool) (i j : I) (hp : p ≠ 0) (r : ℝ) :
    avg (sine p r * side b (response (flat_space s) (flat s) F) i j) =
    ∑ d, (piece s F b i j (sine p r) (label hp d) +
      piece s F b i j (sine p r) (label (neg_ne_zero.mpr hp) d)) := by
  classical
  let W {q : Lattice} (hq : q ≠ 0) := Finset.univ.image (label hq)
  have mem {q : Lattice} (hq : q ≠ 0) (m : Label) : m ∈ W hq ↔ m.val.1 = q := by
    constructor
    · intro h
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp h
      rfl
    · intro h
      exact Finset.mem_image.mpr ⟨m.val.2, Finset.mem_univ _, Subtype.ext (Prod.ext h.symm rfl)⟩
  have hn := neg_ne_zero.mpr hp
  have hdis : Disjoint (W hp) (W hn) := by
    refine Finset.disjoint_left.mpr fun m hu hv => ?_
    exact (neg_ne_self ℤ Lattice).mpr hp (((mem hn m).mp hv).symm.trans ((mem hp m).mp hu))
  rw [← (pieces s F b i j (sine p r)).tsum_eq,
    tsum_eq_sum (s := W hp ∪ W hn) (fun m hm => piece_away s F b i j p r m
      (fun e => hm (Finset.mem_union_left _ ((mem hp m).mpr e)))
      (fun e => hm (Finset.mem_union_right _ ((mem hn m).mpr e)))),
    Finset.sum_union hdis,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_image (inj hp).injOn) (Finset.sum_image (inj hn).injOn)

theorem zero_mean (s : ℝ) (F : Data) (b : Bool) (i j : I) (r : ℝ) :
    avg (sine 0 r * side b (response (flat_space s) (flat s) F) i j) = 0 := by
  rw [← (pieces s F b i j (sine 0 r)).tsum_eq]
  have e : piece s F b i j (sine 0 r) = 0 := funext fun m =>
    piece_away s F b i j 0 r m m.property (by simpa using m.property)
  simp [e]

private theorem freq_rev (p : Lattice) : freq (-p) = freq p := by
  simp [freq,LatticeTT.freqSq]

private theorem turn_rev (p : Lattice) (A : Tensor ℝ) : turn (-p) A = -turn p A := by
  funext i j
  fin_cases i <;> simp [turn] <;> ring

theorem plane_rev (p : Lattice) (d : Fin 2) :
    plane (-p) d = ((plane p d).1, -(plane p d).2) := by
  simp only [plane,pol_neg,orthogonalPartner,freq_rev,turn_rev,smul_neg]

private theorem row_neg (A : Tensor ℝ) (F : Tensor R) (g : R) :
    row (-A) F g = -row A F g := by
  simp only [row,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

theorem signed_piece (s : ℝ) (F : Data) (b : Bool) (i j : I) (hp : p ≠ 0)
    (r : ℝ) (d : Fin 2) :
    piece s F b i j (sine p r) (label hp d) +
      piece s F b i j (sine p r) (label (neg_ne_zero.mpr hp) d) =
      -(freq p ^ 3 / 2) * side b (plane p d) i j *
        row (side (!b) (plane p d)) (side (!b) F) (cosine p r) := by
  have u : screen s (label hp d) (sine p r) = (-(1/2:ℝ)) • cosine p r :=
    screen_same s (label hp d) r
  have v : screen s (label (neg_ne_zero.mpr hp) d) (sine p r) =
      (1/2:ℝ) • cosine p r := by
    simpa only [label,neg_neg] using screen_opposite s (label (neg_ne_zero.mpr hp) d) r
  rw [piece,piece,u,v,map_smul,map_smul,smul_eq_mul,smul_eq_mul,read_rows,read_rows]
  simp only [label,plane_rev,freq_rev,row_neg]
  cases b <;> simp [side] <;> ring

theorem mixed_sum (s : ℝ) (F : Data) (b : Bool) (i j : I) (hp : p ≠ 0) (r : ℝ) :
    avg (sine p r * side b (response (flat_space s) (flat s) F) i j) =
      ∑ d, -(freq p ^ 3 / 2) * side b (plane p d) i j *
        row (side (!b) (plane p d)) (side (!b) F) (cosine p r) := by
  rw [signed_sum s F b i j hp]
  exact Finset.sum_congr rfl fun d _ => signed_piece s F b i j hp r d

#print axioms signed_sum
#print axioms zero_mean
#print axioms plane_rev
#print axioms signed_piece
#print axioms mixed_sum
end Flat
end ADM.Slice.GraphFlux

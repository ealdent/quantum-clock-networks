import SliceFluxFlatOperator
import SliceFluxGerm

/-! # Germ locality of the equal-horizontal-time gravitational impulse -/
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

variable {x : Point} {f g : R}

private theorem dsame (h : Same x f g) (i : I) :
    Same x (chart.d i f) (chart.d i g) := by
  unfold Same Filter.EventuallyEq at h ⊢
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  exact Same.slope_eq hy i

theorem third_germ {A B : Tensor R} (h : ∀ i j, Same x (A i j) (B i j)) (i j : I) :
    eval x (third A i j) = eval x (third B i j) := by
  simp only [third,map_sum,map_smul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [(dsame (dsame (h m n) c) b).slope_eq a]

#print axioms third_germ
end Flat

/-- Equal germs give equal responses, even on two different horizontal graphs
    when both the input and output graph in each experiment are the same. -/
theorem flat_congr (s t : ℝ) (F G : Data) (x : Point) (h : ∀ᶠ y in 𝓝 x, EqAt F G y) :
    EqAt (response (flat_space s) (flat s) F) (response (flat_space t) (flat t) G) x := by
  rw [flat_response,flat_response]
  constructor
  · exact Flat.third_germ (fun i j => h.mono fun _ hy => hy.2 i j)
  · intro i j
    simp only [Pi.neg_apply,map_neg]
    rw [Flat.third_germ (A := F.1) (B := G.1) (x := x)
      (fun m n => h.mono fun _ hy => hy.1 m n) i j]

theorem flat_local (s : ℝ) (F : Data) (x : Point) (h : ∀ᶠ y in 𝓝 x, ZeroAt F y) :
    ZeroAt (response (flat_space s) (flat s) F) x := by
  have he : ∀ᶠ y in 𝓝 x, EqAt 0 F y := by
    filter_upwards [h] with y hy
    constructor
    · intro i j
      simp [hy.1 i j]
    · intro i j
      simp [hy.2 i j]
  apply (flat_congr s s 0 F x he).zero
  simp [flat_response,ZeroAt,Flat.third]

#print axioms flat_congr
#print axioms flat_local
end ADM.Slice.GraphFlux

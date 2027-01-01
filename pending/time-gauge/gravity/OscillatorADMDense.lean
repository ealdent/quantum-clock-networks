import OscillatorADMAverage
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
/-! # A universal sequence of positive finite smoothing operators -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace Smoothing
open Set
open Classical

instance cell_compact : CompactSpace (↥cell) := isCompact_iff_compactSpace.mp (show IsCompact cell from isCompact_Icc)

def view (f : R) : C(↥cell,ℝ) := ⟨fun x => eval x.1 f, (smooth f).continuous.comp continuous_subtype_val⟩

/-- Compactness for the uniform norm, with the actual smooth profiles
restricted to a single periodic cell. -/
def CompactSet (S : Set R) : Prop := IsCompact (view '' S)

theorem point_dist (f g : R) (x : Point) :
    |eval x f - eval x g| ≤ dist (view f) (view g) := by
  obtain ⟨y,hy,h⟩ := representative x
  rw [←h f,←h g,←Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist (f := view f) (g := view g) ⟨y,hy⟩

theorem contract (A : Average) (f g : R) (x : Point) :
    |eval x (A.map f) - eval x (A.map g)| ≤ dist (view f) (view g) := by
  rw [←map_sub,←map_sub,abs_le]
  exact A.keeps (f-g) (fun y => by rw [map_sub]; exact abs_le.mp (point_dist f g y)) x

private def dense (n : ℕ) : R :=
  (TopologicalSpace.denseSeq (Set.range view) n).property.choose

private theorem dense_spec (f : R) {ε : ℝ} (he : 0 < ε) :
    ∃ n, dist (view f) (view (dense n)) < ε := by
  obtain ⟨n,e⟩ := (TopologicalSpace.denseRange_denseSeq (Set.range view)).exists_dist_lt
    ⟨view f,Set.mem_range_self f⟩ he
  refine ⟨n,?_⟩
  rw [dense,(TopologicalSpace.denseSeq (Set.range view) n).property.choose_spec]
  exact e

private def group (n : ℕ) : Finset R := (Finset.range n).image dense

def smoothMap (n : ℕ) : Average :=
  (finite_approx (group n) (show 0 < 1/((n:ℝ)+1) by positivity)).choose

private theorem dense_close {ε : ℝ} (he : 0 < ε) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ x, |eval x ((smoothMap n).map (dense j)) - eval x (dense j)| < ε := by
  filter_upwards [eventually_gt_atTop j,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with n hj hn x
  exact ((finite_approx (group n) (show 0 < 1/((n:ℝ)+1) by positivity)).choose_spec _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)) x).trans_lt hn

/-- The sequence is fixed independently of the patch. It converges
uniformly on each sup-norm compact family. -/
theorem smooth_close {S : Set R} (h : CompactSet S) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f ∈ S, ∀ x, |eval x ((smoothMap n).map f) - eval x f| < ε := by
  let U (j : ℕ) := Metric.ball (view (dense j)) (ε/3)
  have full : view '' S ⊆ ⋃ j, U j := by
    rintro _ ⟨f,_,rfl⟩
    obtain ⟨j,e⟩ := dense_spec f (show 0 < ε/3 by positivity)
    exact mem_iUnion.mpr ⟨j,e⟩
  obtain ⟨T,hT⟩ := IsCompact.elim_finite_subcover h U (fun _ => Metric.isOpen_ball) full
  filter_upwards [eventually_all.mpr (fun j : T => dense_close
    (show 0 < ε/3 by positivity) j.val)] with n hn f hf x
  obtain ⟨j,hj,k⟩ := mem_iUnion₂.mp (hT (mem_image_of_mem view hf))
  have d : dist (view f) (view (dense j)) < ε/3 := Metric.mem_ball.mp k
  have a := (contract (smoothMap n) f (dense j) x).trans_lt d
  have b := hn ⟨j,hj⟩ x
  have e := (point_dist f (dense j) x).trans_lt d
  rw [abs_sub_comm] at e
  apply (abs_sub_le _ (eval x ((smoothMap n).map (dense j))) _).trans_lt
  have w := abs_sub_le (eval x ((smoothMap n).map (dense j))) (eval x (dense j)) (eval x f)
  linarith

#print axioms contract
#print axioms smooth_close
end Smoothing
end ADM.Quantum.HalfFock.Oscillator.Approx

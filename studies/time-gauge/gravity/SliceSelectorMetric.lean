import SliceSelector
import SliceBlockLimit
import SliceLocalFormMetric
import SliceReductionSpatial

/-! # Exact separated products at each resolution for all evolved spatial entries -/
noncomputable section
namespace ADM.Slice.Selector
open Pair MeasureTheory Set
open LocalAction.Torus (chord chord_symm)
open scoped InnerProduct InnerProductSpace Real Topology ENNReal
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1300000

open Quantum
open NeutralPoint (evolved evolvedFull_compress)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral)
open LocalForm (metric Budget LocalOn)
variable {s c a : ℝ} {u : Atlas s c}
  (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ)

theorem uniform_entry (t : ℝ) (x y : X) (i k : I) :
    evolved β ρ w h t x i k = evolved β ρ w h t y i k := by
  rw [← evolvedFull_compress,← evolvedFull_compress]
  exact (Reduction.vacuum_moves β ρ w h t i k).reduced Reduction.neutral_fixed x y

/-- A single selector and action for all nine entries and all times. -/
def spatial (δ t : ℝ) (x : X) (i k : I) : Op (H ↥neutral) :=
  A (min δ 1) x (evolved β ρ w h t 0 i k)

theorem spatial_compress {δ : ℝ} (hd : 0 < δ) (t : ℝ) (x : X) (i k : I) :
    compress (J ↥neutral) (spatial β ρ w h δ t x i k) = evolved β ρ w h t x i k := by
  rw [spatial,A_compress (lt_min hd zero_lt_one) (min_le_right _ _),uniform_entry β ρ w h t 0 x]

theorem spatial_self (δ t : ℝ) (x : X) (i k : I) :
    IsSelfAdjoint (spatial β ρ w h δ t x i k) := by
  apply A_self
  rw [← evolvedFull_compress]
  exact compress_selfAdjoint _ (NeutralPoint.evolvedFull_selfAdjoint _ _ _ _ _ _ _ _)

theorem spatial_covariant (δ t : ℝ) (x d : X) (i k : I) (v : H ↥neutral) :
    T ↥neutral d (spatial β ρ w h δ t x i k v) =
      spatial β ρ w h δ t (d+x) i k (T ↥neutral d v) :=
  equivariant _ _ _ _ _

theorem spatial_zero {δ : ℝ} {x y : X} (hs : δ < chord x y) (r t : ℝ) (i k j l : I) :
    spatial β ρ w h δ r x i k * spatial β ρ w h δ t y j l = 0 :=
  disjoint (lt_of_le_of_lt (min_le_left _ _) hs) _ _

theorem physical_pair (S : Set ℝ) (v : ↥neutral) :
    LocalOn (J ↥neutral) (T ↥neutral) (metric β ρ w h) (W (metric β ρ w h)) 1 0 0 S v :=
  local_on _ _ _

theorem physical_budget (hh : 0 < h) (v : ↥neutral) (t : ℝ) {K : ℝ} (hk : 0 ≤ K) :
    Budget (W (metric β ρ w h)) K v t ↔ v = 0 := by
  rw [budget_iff _ _ _ _ hk]
  exact (Block.Limit.metric_injective β ρ w hh t 0).eq_iff' (map_zero _)

#print axioms uniform_entry
#print axioms spatial_compress
#print axioms spatial_self
#print axioms spatial_covariant
#print axioms spatial_zero
#print axioms physical_pair
#print axioms physical_budget
end ADM.Slice.Selector

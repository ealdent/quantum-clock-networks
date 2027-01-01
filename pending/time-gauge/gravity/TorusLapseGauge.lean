import TorusLapseUnique

/-! # Removing the lapse parametrization and describing the residual freedom -/
noncomputable section
namespace ADM.Quantum.TorusLapse
open TorusSpace Filter
open LocalHessian (sine cosine)
open LatticeTT (Lattice freqSq tensor removed radial)
open LatticeLift (div_add tensor_trace tensor_div)
open LatticeChart
open LatticeGauge (strain strain_entry)
open LatticeAtlas (Free)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 930000
open LatticeGauge (parts strain_eq complete square normSq positive compare)
open Finset
variable {h Z : Tensor R}
variable {c n : ℝ} {B : Tensor R} {N N' : R} {X X' : Vec R}

/-- Metric velocity divided by the squared scale, with unit logarithmic
expansion removed. B measures the correction to the pure trace branch. -/
def tangent (c : ℝ) (h B : Tensor R) (N : R) (X : Vec R) :=
  N • ((-c/2:ℝ) • (delta + h) + B) + lie chart X (delta + h) - (2:ℝ) • (delta + h)

def adjust (c : ℝ) (N : R) := (-c/2:ℝ) • N - (2:ℝ) • (1:R)

theorem lapse_adjust (hc : c ≠ 0) (N : R) : lapse c (adjust c N) = N := by
  apply eval_ext
  intro x
  simp only [lapse,adjust,map_sub,map_smul,map_add,map_one,smul_eq_mul]
  field_simp
  ring

theorem tangent_eq (hc : c ≠ 0) (h B : Tensor R) (N : R) (X : Vec R) :
    tangent c h B N X =
      output h ((-4/c:ℝ) • B) (h + (-2/c:ℝ) • B) (adjust c N) X := by
  rw [output_eq,← physical_eq hc,lapse_adjust hc,tangent]

theorem physical_unique (hc : c ≠ 0) (hh : Free h) (hn : 0 ≤ n) (hs : 297*n < 1)
    (ha : ∀ x, Cap x h n) (hz : ∀ x, Cap x (h + (-2/c:ℝ) • B) n)
    (hu : Free (tangent c h B N X)) :
    Free (tangent c h B N' X') ↔ N' = N ∧ Constant (X'-X) := by
  rw [tangent_eq hc] at hu ⊢
  rw [smooth_unique hh hn hs ha hz hu]
  exact and_congr_left' ⟨fun h' => by rw [← lapse_adjust hc N',h',lapse_adjust hc],
    fun h' => congrArg _ h'⟩

theorem physical_stability (hc : c ≠ 0) (hh : Free h) (hn : 0 ≤ n) (hs : 297*n ≤ 1)
    (ha : ∀ x, Cap x h n) (hz : ∀ x, Cap x (h + (-2/c:ℝ) • B) n)
    (hu : Free (tangent c h B N X)) :
    (1-297*n)^2 * energy (adjust c N) X ≤
      avg (pair ((-4/c:ℝ) • B) ((-4/c:ℝ) • B)) := by
  rw [tangent_eq hc] at hu
  exact estimated hh hn hs ha hz hu

theorem normalize (hh : Free h) (hc : c ≠ 0) (hn : 0 ≤ n) (hs : 297*n < 1)
    (ha : ∀ x, Cap x h n) (hz : ∀ x, Cap x (h + (-2/c:ℝ) • B) n)
    (hu : Free (tangent c h B N X)) (hv : Free (tangent c h B N' X'))
    (hm : ∀ j, avg (X' j) = avg (X j)) : N' = N ∧ X' = X := by
  obtain ⟨he,hx⟩ := (physical_unique hc hh hn hs ha hz hu).mp hv
  exact ⟨he,with_mean hx hm⟩

#print axioms physical_unique
#print axioms physical_stability
#print axioms normalize
end ADM.Quantum.TorusLapse

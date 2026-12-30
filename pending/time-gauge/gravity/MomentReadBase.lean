import MomentTower
import ShapeTower
import MellinGlobal
import MellinClockOrbit

/-! # Reading the positive invariant ratio at a complex power

The same approximants work for every regular configuration. The
compact interval in the proof can depend on the configuration. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Filter HJ
open scoped Topology Polynomial
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2130


variable {z : Q} {p q : ℕ → Wave}

private theorem positive_bounds (f : R) (hf : ∀ x, 0 < eval x f) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x, eval x f ∈ Set.Icc a b := by
  have low : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, 0 < eval x (f - t • (1:R)) := by
    apply uniform_cell (fun t => f - t • (1:R)) (fun r => 0 < r)
    intro x
    simp only [map_sub,map_smul,map_one,smul_eq_mul,mul_one]
    exact ((show Continuous (fun y : ℝ × Point => eval y.2 f - y.1) from
      ((smooth f).continuous.comp continuous_snd).sub continuous_fst).continuousAt.eventually (lt_mem_nhds (by simpa using hf x)))
  have high : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, 0 < eval x (1 - t • f) := by
    apply uniform_cell (fun t => 1 - t • f) (fun r => 0 < r)
    intro x
    simp only [map_sub,map_smul,map_one,smul_eq_mul]
    exact ((show Continuous (fun y : ℝ × Point => 1 - y.1 * eval y.2 f) from
      continuous_const.sub (continuous_fst.mul ((smooth f).continuous.comp continuous_snd))).continuousAt.eventually (lt_mem_nhds (by simp)))
  have pos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,lo,hi⟩ := (pos.and ((low.and high).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,1/t,ht,fun x => ?_⟩
  specialize lo x
  specialize hi x
  rw [map_sub,map_smul,smul_eq_mul,map_one,mul_one] at lo
  rw [map_sub,map_smul,smul_eq_mul,map_one] at hi
  exact ⟨(sub_pos.mp lo).le,(le_div_iff₀ ht).mpr (by rw [mul_comm]; exact (sub_pos.mp hi).le)⟩

theorem ratio_bounds (hz : ShapeTime.Regular z) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x, eval x (region.read z Order.invariantRatio) ∈ Set.Icc a b :=
  positive_bounds _ (ratio_pos hz)

/-- Total notation, extended by zero outside the regular tower domain. -/
def readPower (α : ℂ) (z : Q) (p : ℕ → Wave) : ℂ := by
  classical
  exact if ShapeTime.Regular z ∧ p ∈ Order.tower Order.invariantRatio then
    limUnder atTop (fun n => (approximants α n).sum (fun j c => c * (p j).val z))
  else 0

theorem readPower_irregular (α : ℂ) (hz : ¬ ShapeTime.Regular z) (p : ℕ → Wave) :
    readPower α z p = 0 := by
  rw [readPower,if_neg fun h => hz h.1]

theorem readPower_limit (α : ℂ) (hz : ShapeTime.Regular z)
    (hp : p ∈ Order.tower Order.invariantRatio) :
    Tendsto (fun n => (approximants α n).sum (fun j c => c * (p j).val z)) atTop
      (𝓝 (readPower α z p)) := by
  obtain ⟨a,b,ha,hy⟩ := ratio_bounds hz
  obtain ⟨l,h⟩ := tower_limit hp α z ha hy
  have e := h (approximants α) (uniform α ha)
  rw [readPower,if_pos ⟨hz,hp⟩,e.limUnder_eq]
  exact e

#print axioms ratio_bounds
#print axioms readPower_limit
end ADM.Quantum.Response.Mellin

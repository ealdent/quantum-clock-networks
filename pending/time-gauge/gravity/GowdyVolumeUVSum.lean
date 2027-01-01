import GowdyVolumeUVSumTower
import GowdyVolumeUVSumCut
import GowdyVolumeUVShort

/-! # The ultraviolet vacuum signal at short times -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

theorem finite_overlap {k : ℝ} (hk : k ≠ 0) (a b : ℝ) (J : ℕ) :
    ⟪Ω,cutoff ground (dressed k a b) J Ω⟫_ℂ =
      ∏ n ∈ Finset.range J, (phase (-(theta (omega k n) a b)) * (solve (omega k n) a).vac b) := by
  rw [Ω,cutoff_vacuum]
  exact Finset.prod_congr rfl (fun n _ => dressed_vac hk a b n)

/-- The constant is uniform over a bounded signed-momentum band, including
momenta arbitrarily close to zero. No radiation cutoff remains. -/
theorem short_tower (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} {a b k : ℝ},
    0 < m → |a| ≤ 1 → |b| ≤ 1 → |b-a| ≤ 1/(m:ℝ) → k ≠ 0 → |k| ≤ K →
    ‖⟪Ω,tower k a b Ω⟫_ℂ - phase (-(k * (delta a b * «partial» m)))‖ ≤ C / m := by
  obtain ⟨C,hC,h⟩ := short K
  refine ⟨C,hC,?_⟩
  intro m a b k hm ha hb hab hk hK
  have hs := (tendsto_const_nhds (x := Ω)).inner (𝕜 := ℂ) (tower_tendsto k a b Ω)
  apply le_of_tendsto (hs.sub_const (phase (-(k * (delta a b * «partial» m))))).norm
  filter_upwards [eventually_ge_atTop m] with J hJ
  simp only [finite_overlap hk]
  exact h hm hJ ha hb hab hk hK

def primitive (t : ℝ) : ℝ := -Real.exp (-t)/(32*Real.pi)

theorem delta_eq (a b : ℝ) : delta a b = primitive b - primitive a := by
  unfold primitive delta
  ring

theorem primitive_strict : StrictMono primitive := by
  intro a b h
  exact div_lt_div_of_pos_right (neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg h))) (by positivity)

theorem delta_pos {a b : ℝ} (h : a < b) : 0 < delta a b := by
  rw [delta_eq]
  exact sub_pos.mpr (primitive_strict h)

#print axioms finite_overlap
#print axioms short_tower
#print axioms primitive
#print axioms delta_eq
#print axioms primitive_strict
#print axioms delta_pos

end ADM.Gowdy.VolumeUV

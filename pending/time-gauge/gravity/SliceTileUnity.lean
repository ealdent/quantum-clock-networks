import SliceTileMass

/-! # Partition of unity off the time diagonal -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
variable {x y : ℝ} {i j : ℤ} {n : ℕ}

theorem step_nonneg (n : ℕ) (x y : ℝ) : 0 ≤ mass n x y := by
  rw [← (share_sum n x y).tsum_eq]
  exact tsum_nonneg fun p => share_nonneg _ p x y

theorem size_limit : Tendsto size atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem flat_late (h : x ≠ y) : ∀ᶠ n in atTop, flat n x y = 0 := by
  have hp : 0 < |x-y|/4 := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
  filter_upwards [size_limit.eventually (gt_mem_nhds hp)] with n hn
  apply near_zero
  rw [pos,pos,← sub_div,abs_div,abs_of_pos (size_pos n),le_div_iff₀ (size_pos n)]
  linarith

theorem mass_sum (h : x ≠ y) (hs : |x-y| ≤ 1) :
    HasSum (fun n => mass n x y) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => step_nonneg n x y)]
  have hz : flat 0 x y = 1 := by simpa [flat,pos,size] using near_one hs
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [flat_late h] with n hn
  rw [show (∑ i ∈ Finset.range n, mass i x y) = flat 0 x y - flat n x y from
    Finset.sum_range_sub' (fun i => flat i x y) n,hz,hn,sub_zero]

abbrev Edge := ℕ × ℤ × ℤ

def piece (x y : ℝ) (e : Edge) : ℝ := share e.1 e.2 x y

theorem unity (h : x ≠ y) (hs : |x-y| ≤ 1) : HasSum (piece x y) 1 := by
  have h₀ : 0 ≤ piece x y := fun e => share_nonneg _ _ x y
  have hb : (fun n => ∑' p, piece x y (n,p)) = fun n => mass n x y :=
    funext fun n => (share_sum n x y).tsum_eq
  have ht := mass_sum h hs
  have hh : Summable (piece x y) := (summable_prod_of_nonneg h₀).mpr
    ⟨fun n => (share_sum n x y).summable,hb.symm ▸ ht.summable⟩
  exact hh.hasSum_iff.mpr (by rw [hh.tsum_prod,hb,ht.tsum_eq])
#print axioms step_nonneg
#print axioms size_limit
#print axioms flat_late
#print axioms mass_sum
#print axioms unity

end Mesh

end ADM.Slice

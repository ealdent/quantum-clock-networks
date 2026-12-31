import SliceFoldBranch

/-! # The missing outcome when one compresses an entire measurement -/
noncomputable section
namespace ADM.Slice.Fold
open MeasureTheory Filter Shift Pair
open Gowdy.Weyl (W)
open scoped Topology InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

/-- Compressing a branch operator and then squaring can lose probability.
The omitted norm is exactly the part sent to negative frequencies. -/
theorem branch_split (A : Op H) (v : Hardy.Space) :
    ‖compress Hardy.embed A v‖^2 + ‖leak Hardy.embed A v‖^2 =
      ‖A (Hardy.embed v)‖^2 := by
  let y := compress Hardy.embed A v
  let z := leak Hardy.embed A v
  have hz : ⟪Hardy.embed y,z⟫_ℂ = 0 := by
    change ⟪Hardy.embed.toContinuousLinearMap y,leak Hardy.embed A v⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right,leak_orthogonal,inner_zero_right]
  have he : Hardy.embed y + z = A (Hardy.embed v) := add_sub_cancel _ _
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz
  rw [he,Hardy.embed.norm_map] at hs
  simp only [sq]
  exact hs.symm

variable {ι : Type} [Fintype ι] (A : ι → Mult)
  (hc : ∀ x : H, ∑ i, ‖(A i).op x‖^2 = ‖x‖^2)

include hc in
theorem family_split (v : Hardy.Space) :
    (∑ i, ‖compress Hardy.embed (A i).op v‖^2) +
      (∑ i, ‖leak Hardy.embed (A i).op v‖^2) = ‖v‖^2 := by
  rw [← Finset.sum_add_distrib]
  simp only [branch_split,hc,Hardy.embed.norm_map]

include hc in
/-- After any fixed prefix, the entire missing probability of a finite
measurement tends to zero. This concerns the unnormalized branch vector. -/
theorem family_loss (p : Word) {x : H} {v : ℕ → Hardy.Space}
    (hv : Tendsto (fun n : ℕ => ‖Hardy.embed (v n) - W 0 (n:ℝ) x‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i, ‖leak Hardy.embed (A i).op (p.hardy (v n))‖^2) atTop (𝓝 0) := by
  have hs := tendsto_finset_sum Finset.univ fun i _ => ((p.apply (A i)).weights hv).2
  simp only [Word.hardy,Word.original,ContinuousLinearMap.mul_apply,hc] at hs
  have h := (p.weights hv).2.sub hs
  rw [sub_self] at h
  exact h.congr fun n => sub_eq_iff_eq_add'.mpr (family_split A hc (p.hardy (v n))).symm

include hc in
theorem family_conditional_loss (p : Word) {x : H} {v : ℕ → Hardy.Space}
    (hv : Tendsto (fun n : ℕ => ‖Hardy.embed (v n) - W 0 (n:ℝ) x‖) atTop (𝓝 0))
    (hx : p.original x ≠ 0) :
    Tendsto (fun n => (∑ i, ‖leak Hardy.embed (A i).op (p.hardy (v n))‖^2) /
      ‖p.hardy (v n)‖^2) atTop (𝓝 0) := by
  simpa only [zero_div] using
    (family_loss A hc p hv).div (p.weights hv).2 (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

#print axioms branch_split
#print axioms family_split
#print axioms family_loss
#print axioms family_conditional_loss
end ADM.Slice.Fold

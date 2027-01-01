import GowdyVolumeRotorBase

/-! # Finite variance estimates for sums of local terms

Two independent copies simplify counting. Mixed terms vanish when
the links do not meet, so each link contributes at most three terms.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2600

variable {ι : Type} [Fintype ι] {N : ℕ} [NeZero N]

def average (p : ι → ℝ) := (Fintype.card ι : ℝ)⁻¹ * ∑ i, p i

theorem average_sub [Nonempty ι] (p : ι → ℝ) : ∑ i, (p i - average p) = 0 := by
  have hn := Fintype.card_pos (α := ι)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,average,
    mul_inv_cancel_left₀ (by positivity),sub_self]

theorem average_square [Nonempty ι] (p : ι → ℝ) :
    ∑ t : ι × ι, (p t.1 - p t.2)^2 =
      2 * Fintype.card ι * ∑ c, (p c - average p)^2 := by
  let q := fun c => p c - average p
  have hz : ∑ c, q c = 0 := average_sub p
  have he (c d : ι) : (p c - p d)^2 = q c ^ 2 - (2 * q c) * q d + q d ^ 2 := by
    dsimp only [q]
    ring
  rw [Fintype.sum_prod_type]
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hz,
    mul_zero,sub_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  dsimp only [q]
  ring

private theorem average_pair {g h : ι → ℝ} {R : ℝ} (hg : ∀ c, |g c| ≤ R)
    (hh : ∀ c, |h c| ≤ R) : ∑ c, g c * h c ≤ Fintype.card ι * R^2 := by
  have he (c : ι) : g c * h c ≤ R^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,sq]
    exact mul_le_mul (hg c) (hh c) (abs_nonneg _) ((abs_nonneg _).trans (hg c))
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun c _ => he c)

private theorem average_link {g : ZMod N → ι → ℝ} {R : ℝ} (hg : ∀ i c, |g i c| ≤ R)
    (ho : ∀ i j, j ≠ i → j ≠ i-1 → j ≠ i+1 → ∑ c, g i c * g j c = 0) (i : ZMod N) :
    ∑ j, ∑ c, g i c * g j c ≤ 3 * (Fintype.card ι * R^2) := by
  let J : Finset (ZMod N) := {i,i-1,i+1}
  have hc : J.card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have he : ∑ j, ∑ c, g i c * g j c = ∑ j ∈ J, ∑ c, g i c * g j c := by
    symm
    refine Finset.sum_subset (Finset.subset_univ J) ?_
    intro j _ hj
    simp only [J,Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    exact ho i j hj.1 hj.2.1 hj.2.2
  rw [he]
  refine (Finset.sum_le_sum (s := J) (fun j _ => average_pair (hg i) (hg j))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem average_links {g : ZMod N → ι → ℝ} {R : ℝ} (hg : ∀ i c, |g i c| ≤ R)
    (ho : ∀ i j, j ≠ i → j ≠ i-1 → j ≠ i+1 → ∑ c, g i c * g j c = 0) :
    ∑ c, (∑ i, g i c)^2 ≤ N * (3 * (Fintype.card ι * R^2)) := by
  have he (c : ι) : (∑ i, g i c)^2 = ∑ i, ∑ j, g i c * g j c := by
    rw [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [he]
  rw [Finset.sum_comm]
  have hi (i : ZMod N) : ∑ c, ∑ j, g i c * g j c ≤ 3 * (Fintype.card ι * R^2) := by
    rw [Finset.sum_comm]
    exact average_link hg ho i
  simpa only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)


#print axioms average
#print axioms average_sub
#print axioms average_square
#print axioms average_links
end ADM.Gowdy.VolumeRotor

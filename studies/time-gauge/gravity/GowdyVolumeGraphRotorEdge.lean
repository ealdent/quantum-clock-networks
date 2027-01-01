import GowdyVolumeGraphRotorBase

/-! # A two-step estimate for the finite rotor
For each spatial edge and each pair of configurations displaced by two
unit kicks, at least one endpoint pays for a spatial difference in q.
The centered momentum controls the remaining displacement.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open VolumeRotor
open scoped InnerProductSpace
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 3000

variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar b : ℝ)
local notation "A" => lattice N m δ η hbar

private theorem norm_pair (x y : ℂ) :
    ‖x‖^2 + ‖y‖^2 ≤ 2*‖y-x‖^2 + 3*‖x‖^2 := by
  have h := norm_add_le (y-x) x
  rw [sub_add_cancel] at h
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖y-x‖ - ‖x‖)]

private theorem pair_estimate {x y : ℂ} {α p q r : ℝ}
    (ha : 0 ≤ α) (hq : 0 ≤ q) (hr : 0 ≤ r) (hp : α*‖y-x‖^2 ≤ p)
    (h : 3*α*‖x‖^2 ≤ q ∨ 3*α*‖y‖^2 ≤ r) :
    α * (‖x‖^2 + ‖y‖^2) ≤ 2*p + q + r := by
  rcases h with h | h
  · linarith only [hp,hr,h,mul_le_mul_of_nonneg_left (norm_pair x y) ha]
  · have ht := norm_pair y x
    rw [norm_sub_rev] at ht
    linarith only [hp,hq,h,mul_le_mul_of_nonneg_left ht ha]

theorem rotor_pair (hN : 2 ≤ N) (hm : 3 ≤ m)
    (i : ZMod N) (x : Space N m) (c : Config N m) :
    let u : Config N m := oneKick i
    let g := Real.exp b • diff (A).q i x
    gap δ hbar b * (‖x c‖^2 + ‖x (c+u+u)‖^2) ≤
      2*(spacing N ^ 2 * ‖(A).p i x (c+u)‖^2) +
        spacing N ^ 2 * ‖g c‖^2 + spacing N ^ 2 * ‖g (c+u+u)‖^2 := by
  let u : Config N m := oneKick i
  let g := Real.exp b • diff (A).q i x
  have he (y : Config N m) (hy : (y (i+1)).1 ≠ (y i).1) :
      3*gap δ hbar b * ‖x y‖^2 ≤ spacing N ^ 2 * ‖g y‖^2 := by
    have hgap : 3*gap δ hbar b ≤ (Real.exp b*δ)^2 := by
      unfold gap
      linarith only [min_le_right ((hbar/(2*δ))^2) ((Real.exp b*δ)^2/3)]
    exact (mul_le_mul_of_nonneg_right hgap (sq_nonneg _)).trans
      (gradient_edge δ η hbar b i x y hy)
  dsimp only
  refine pair_estimate (gap_nonneg δ hbar b) (by positivity) (by positivity) ?_ ?_
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans_eq
      (momentum_edge δ η hbar i x c)
  · exact (kick_separates hN hm i c).imp (he c) (he (c+u+u))

private theorem translate_once (u : Config N m) (x : Space N m) :
    (∑ c, ‖x (c+u)‖^2) = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp (Equiv.addRight u) (fun c => ‖x c‖^2)

private theorem translate_twice (u : Config N m) (x : Space N m) :
    (∑ c, ‖x (c+u+u)‖^2) = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp ((Equiv.addRight u).trans (Equiv.addRight u)) (fun c => ‖x c‖^2)

private theorem sum_pair (u : Config N m) (x p g : Space N m) (α h : ℝ)
    (he : ∀ c, α * (‖x c‖^2 + ‖x (c+u+u)‖^2) ≤
      2*(h^2 * ‖p (c+u)‖^2) + h^2 * ‖g c‖^2 + h^2 * ‖g (c+u+u)‖^2) :
    α * ‖x‖^2 ≤ h^2 * (‖p‖^2 + ‖g‖^2) := by
  have hr := Finset.sum_le_sum (s := Finset.univ) (fun c _ => he c)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hr
  rw [translate_once,translate_twice,translate_twice,
    ← EuclideanSpace.norm_sq_eq x,← EuclideanSpace.norm_sq_eq g] at hr
  linarith only [hr]

theorem rotor_edge (hN : 2 ≤ N) (hm : 3 ≤ m) (i : ZMod N) (x : Space N m) :
    gap δ hbar b * ‖x‖^2 ≤ spacing N ^ 2 * siteEnergy A b i x := by
  have hs := sum_pair (oneKick i) x ((A).p i x) (Real.exp b • diff (A).q i x)
    (gap δ hbar b) (spacing N) (rotor_pair δ η hbar b hN hm i x)
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  unfold siteEnergy
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

#print axioms rotor_pair
#print axioms rotor_edge

end ADM.Gowdy.VolumeGraph

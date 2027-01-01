import GowdyVolumeGraphMeshMove

/-! # Spectral cost of a displacement covering several mesh steps -/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open VolumeRotor
open scoped InnerProductSpace
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 3000

variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar b : ℝ)
local notation "A" => lattice N m δ η hbar

private theorem two_point (x y : ℂ) {α p q : ℝ} (ha : 0 ≤ α)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 3*α*‖x‖^2 ≤ p ∨ 3*α*‖y‖^2 ≤ q) :
    α * (‖x‖^2 + ‖y‖^2) ≤ 2*α*‖y-x‖^2 + p + q := by
  have he (x y : ℂ) : ‖x‖^2 + ‖y‖^2 ≤ 2*‖y-x‖^2 + 3*‖x‖^2 := by
    have h₀ := norm_add_le (y-x) x
    rw [sub_add_cancel] at h₀
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h₀ 2,sq_nonneg (‖y-x‖-‖x‖)]
  rcases h with h | h
  · linarith only [hq,h,mul_le_mul_of_nonneg_left (he x y) ha]
  · have ht := he y x
    rw [norm_sub_rev] at ht
    linarith only [hp,h,mul_le_mul_of_nonneg_left ht ha]

private theorem sum_two_point (i : ZMod N) (r : ℕ) (x g : Space N m) (α h : ℝ)
    (he : ∀ c, α * (‖x c‖^2 + ‖move i r x c‖^2) ≤
      2*α*‖(move i r x - x) c‖^2 + h^2 * ‖g c‖^2 + h^2 * ‖move i r g c‖^2) :
    α * ‖x‖^2 ≤ α * ‖move i r x - x‖^2 + h^2 * ‖g‖^2 := by
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun c _ => he c)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at ht
  rw [← EuclideanSpace.norm_sq_eq x,← EuclideanSpace.norm_sq_eq (move i r x),
    ← EuclideanSpace.norm_sq_eq (move i r x - x),← EuclideanSpace.norm_sq_eq g,
    ← EuclideanSpace.norm_sq_eq (move i r g),LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map] at ht
  linarith only [ht]

theorem hop_edge {r : ℕ} (hr : 0 < r) (hN : 2 ≤ N) (hm : 4*r ≤ m)
    (i : ZMod N) (x : Space N m) :
    gap ((r:ℝ)*δ) hbar b * ‖x‖^2 ≤ spacing N ^ 2 * siteEnergy A b i x := by
  let α := gap ((r:ℝ)*δ) hbar b
  let g := Real.exp b • diff (A).q i x
  have hp (c : Config N m)
      (hc : (r:ℤ) ≤ |(c (i+1)).1.valMinAbs - (c i).1.valMinAbs|) :
      3*α*‖x c‖^2 ≤ spacing N ^ 2 * ‖g c‖^2 := by
    have hgap : 3*α ≤ (Real.exp b*((r:ℝ)*δ))^2 := by
      unfold α gap
      linarith only [min_le_right ((hbar/(2*((r:ℝ)*δ)))^2)
        ((Real.exp b*((r:ℝ)*δ))^2/3)]
    exact (mul_le_mul_of_nonneg_right hgap (sq_nonneg _)).trans
      (hop_gradient δ η hbar b i x c hc)
  refine (sum_two_point i r x g α (spacing N) ?_).trans ?_
  · intro c
    rw [PiLp.sub_apply]
    refine two_point _ _ (gap_nonneg _ _ _) (by positivity) (by positivity) ?_
    rw [move_apply,move_apply]
    exact (hop_separates hN hm i c).imp (hp c) (hp (c + hop i r : Config N m))
  · have hn := momentum_hops δ η hbar b hr i x
    refine (add_le_add hn (le_refl (spacing N ^ 2 * ‖g‖^2))).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem hop_lower {r : ℕ} (hr : 0 < r) (hN : 2 ≤ N) (hm : 4*r ≤ m)
    (x : Space N m) :
    (N:ℝ)^2 * gap ((r:ℝ)*δ) hbar b * ‖x‖^2 ≤ (⟪x,C A b x⟫_ℂ).re := by
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hop_edge δ η hbar b hr hN hm i x)
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,← Finset.mul_sum] at he
  have hh : spacing N * (N:ℝ) = 2*Real.pi := by
    simpa only [ZMod.card] using spacing_cover N
  rw [C_inner,← hh]
  linear_combination (N:ℝ) * he

theorem hop_physical_lower {r : ℕ} (hr : 0 < r) (hN : 2 ≤ N) (hm : 4*r ≤ m)
    (x : fixed A) :
    (N:ℝ)^2 * gap ((r:ℝ)*δ) hbar b * ‖x‖^2 ≤ (⟪x,(physical A).C b x⟫_ℂ).re := by
  change (N:ℝ)^2 * gap ((r:ℝ)*δ) hbar b * ‖(x : Space N m)‖^2 ≤
    (⟪(x : Space N m),((physical A).C b x : Space N m)⟫_ℂ).re
  rw [physical_C]
  exact hop_lower δ η hbar b hr hN hm x.val

#print axioms hop_edge
#print axioms hop_lower
#print axioms hop_physical_lower

end ADM.Gowdy.VolumeGraph

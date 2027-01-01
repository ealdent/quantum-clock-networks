import GowdyVolumeRotorSelect

/-! # A centered potential bound on all spatial links

Pair opposite signed q configurations to control the exponential
without a small-field restriction. Each neighboring pair contributes
to the lower bound, which grows as N times the square root of N at
fixed coordinate half-width of the second field.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History VolumeGraph Real
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option maxRecDepth 2900

def opposite (N m : ℕ) : Equiv.Perm (Config N m) where
  toFun c i := (-(c i).1,(c i).2)
  invFun c i := (-(c i).1,(c i).2)
  left_inv c := by funext i; simp
  right_inv c := by funext i; simp

def noise (N m : ℕ) (η : ℝ) := (N * sqrt N / 2) * (η * (↑(m / 2) : ℝ))^2

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η b : ℝ} {z : ℂ}

omit [NeZero N] in
theorem q_opposite (hδ : 0 ≤ δ) (i : ZMod N) (c : Config N m) :
    0 ≤ readQ δ i c + readQ δ i (opposite N m c) := by
  let q := (c i).1
  change 0 ≤ δ * (q.valMinAbs : ℝ) + δ * ((-q).valMinAbs : ℝ)
  by_cases h : 2 * q.val = m
  · have hn : 0 ≤ q.valMinAbs := (ZMod.valMinAbs_nonneg_iff q).mpr (by omega)
    rw [q.neg_eq_self_iff.mpr (Or.inr h)]
    positivity
  rw [ZMod.valMinAbs_neg_of_ne_half h,Int.cast_neg,mul_neg,add_neg_cancel]

omit [NeZero N] in
theorem exp_opposite (hδ : 0 ≤ δ) (i : ZMod N) (c : Config N m) :
    2 ≤ (exp (readQ δ i c))^2 + (exp (readQ δ i (opposite N m c)))^2 := by
  rw [sq,sq,← exp_add,← exp_add]
  linarith only [q_opposite hδ i c,add_one_le_exp (readQ δ i c + readQ δ i c),
    add_one_le_exp (readQ δ i (opposite N m c) + readQ δ i (opposite N m c))]

private theorem paired_bound {ι : Type} [Fintype ι] (e : Equiv.Perm ι) (Y : Wave ι) {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ c, 2*D ≤ ‖Y c‖ + ‖Y (e c)‖) :
    D^2 * ‖uniform ι‖^2 ≤ ‖Y‖^2 := by
  have he (c : ι) : D^2 * (‖uniform ι c‖^2 + ‖uniform ι c‖^2) ≤
      ‖Y c‖^2 + ‖pull e Y c‖^2 := by
    rw [uniform_apply,norm_one,pull_apply]
    have hs := pow_le_pow_left₀ (by positivity) (h c) 2
    linarith only [hs,sq_nonneg (‖Y c‖ - ‖Y (e c)‖)]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun c _ => he c)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at ht
  rw [← EuclideanSpace.norm_sq_eq (uniform ι),← EuclideanSpace.norm_sq_eq Y,
    ← EuclideanSpace.norm_sq_eq (pull e Y),LinearIsometryEquiv.norm_map] at ht
  linarith only [ht]

variable {X : Space N m}

theorem LinkState.link_noise (hX : LinkState δ η b z X) (hN : 3 ≤ N) (hδ : 0 ≤ δ)
    {r : ℕ} (hr : r ≤ m / 2) (i : ZMod N) :
    (2 * N * (η*r)^2)^2 * ‖uniform (Config N m)‖^2 ≤ ‖selectLink r i X‖^2 := by
  apply paired_bound (opposite N m) _ (by positivity)
  intro c
  rw [mul_comm 2 (2 * N * (η*r)^2)]
  refine (mul_le_mul_of_nonneg_left (exp_opposite hδ i c) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (hX.select_lower hN hr _ _) (hX.select_lower hN hr _ _)

theorem LinkState.noise_lower (hX : LinkState δ η b z X) (hN : 3 ≤ N) (hδ : 0 ≤ δ) :
    noise N m η * ‖uniform (Config N m)‖ ≤ ‖X‖ := by
  have ht := (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hX.link_noise hN hδ le_rfl i)).trans (hX.sum_select hN (m / 2))
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at ht
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [noise,mul_pow,mul_pow,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith only [ht]


#print axioms opposite
#print axioms noise
#print axioms q_opposite
#print axioms exp_opposite
#print axioms LinkState.link_noise
#print axioms LinkState.noise_lower
end ADM.Gowdy.VolumeRotor

import GowdyVolumeRotorLink

/-! # Isolating link fluctuations of the spatial potential

Every scalar subtraction drops out. Distinct link tests annihilate
each other on these vectors, including neighboring links.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History VolumeGraph Real
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η b : ℝ} {z : ℂ}

def LinkState (δ η b : ℝ) (z : ℂ) (X : Space N m) : Prop :=
  ∀ c, X c = (potential δ η b c : ℂ) - z

def selectLink (r : ℕ) (i : ZMod N) (X : Space N m) :=
  mixed (bump m r i) (bump m r (i+1)) X

variable {X : Space N m}

theorem LinkState.select_eq (hX : LinkState δ η b z X) (hN : 3 ≤ N) (r : ℕ) (i : ZMod N)
    (c : Config N m) :
    selectLink r i X c = ((-2 * N * (exp (readQ δ i c))^2 *
      jump η r i c * jump η r (i+1) c : ℝ) : ℂ) := by
  rw [selectLink,mixed_apply,hX,hX,hX,hX,← potential_cross hN δ η b]
  simp only [Complex.ofReal_sub,sub_sub_sub_cancel_right]

theorem LinkState.select_abs (hX : LinkState δ η b z X) (hN : 3 ≤ N) (r : ℕ) (i : ZMod N)
    (c : Config N m) :
    ‖selectLink r i X c‖ = 2 * N * (exp (readQ δ i c))^2 *
      |jump η r i c| * |jump η r (i+1) c| := by
  rw [hX.select_eq hN,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul,
    abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (sq_nonneg _)]

theorem LinkState.select_off (hX : LinkState δ η b z X) (hN : 3 ≤ N) (r : ℕ)
    {i j : ZMod N} (h : j ≠ i) (h' : j+1 ≠ i) :
    difference (bump m r i) (selectLink r j X) = 0 := by
  ext c
  rw [difference_apply,hX.select_eq hN,hX.select_eq hN,readQ_bump]
  simp only [jump,bump_off h,bump_off h',sub_self,PiLp.zero_apply]

theorem LinkState.select_pair (hX : LinkState δ η b z X) (hN : 3 ≤ N) (r : ℕ)
    {i j : ZMod N} (hij : i ≠ j) : selectLink r i (selectLink r j X) = 0 := by
  change difference _ (difference _ (selectLink _ _ _)) = 0
  by_cases h : j+1 = i
  · have h₁ : j ≠ i+1 := by rw [← h]; exact (two_steps hN j).symm
    have h₂ : j+1 ≠ i+1 := by simpa using hij.symm
    rw [hX.select_off hN r h₁ h₂,difference_zero]
  · rw [difference_swap,hX.select_off hN r hij.symm h,difference_zero]

theorem LinkState.sum_select (hX : LinkState δ η b z X) (hN : 3 ≤ N) (r : ℕ) :
    ∑ i, ‖selectLink r i X‖^2 ≤ 16 * ‖X‖^2 :=
  mixed_sum (bump m r) (fun i => bump m r (i+1)) X fun _ _ h => hX.select_pair hN r h

theorem LinkState.select_lower (hX : LinkState δ η b z X) (hN : 3 ≤ N) {r : ℕ}
    (hr : r ≤ m / 2) (i : ZMod N) (c : Config N m) :
    (2 * N * (η*r)^2) * (exp (readQ δ i c))^2 ≤ ‖selectLink r i X c‖ := by
  rw [hX.select_abs hN]
  calc
    _ = 2 * N * (exp (readQ δ i c))^2 * (|η| * r) * (|η| * r) := by
      rw [mul_assoc _ (|η| * r),← sq,mul_pow |η|,sq_abs]
      ring
    _ ≤ _ := by gcongr <;> exact jump_bound hr _ _ _


#print axioms LinkState
#print axioms selectLink
#print axioms LinkState.select_eq
#print axioms LinkState.select_abs
#print axioms LinkState.select_off
#print axioms LinkState.select_pair
#print axioms LinkState.sum_select
#print axioms LinkState.select_lower
end ADM.Gowdy.VolumeRotor

import GowdyVolumeRotorAverage
import GowdyVolumeRotorRange

/-! # Decorrelation of disjoint link energies

Swapping a pair of adjacent sites between two copies of the
configuration reverses their link difference. It leaves the link
difference at a disjoint pair unchanged.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History VolumeGraph Real
open scoped InnerProductSpace
set_option maxHeartbeats 1150000
set_option maxRecDepth 2700

variable {N m : ℕ}

abbrev Copies (N m : ℕ) := Config N m × Config N m

def switchPair (i : ZMod N) (t : Copies N m) : Copies N m :=
  (fun j => if j = i ∨ j = i+1 then t.2 j else t.1 j,
   fun j => if j = i ∨ j = i+1 then t.1 j else t.2 j)

theorem switch_twice (i : ZMod N) (t : Copies N m) : switchPair i (switchPair i t) = t := by
  apply Prod.ext <;> funext j <;> by_cases h : j = i ∨ j = i+1 <;> simp [switchPair,h]

def switchPerm (m : ℕ) (i : ZMod N) : Equiv.Perm (Copies N m) where
  toFun := switchPair i
  invFun := switchPair i
  left_inv := switch_twice i
  right_inv := switch_twice i

def gapWall (δ η b : ℝ) (i : ZMod N) (t : Copies N m) : ℝ :=
  rawWall δ η b i t.1 - rawWall δ η b i t.2

theorem gap_reverse (δ η b : ℝ) (i : ZMod N) (t : Copies N m) :
    gapWall δ η b i (switchPerm m i t) = -gapWall δ η b i t := by
  simp [gapWall,rawWall,readQ,readPsi,switchPerm,switchPair]

theorem gap_preserved (δ η b : ℝ) {i j : ZMod N} (h : j ≠ i) (hm : j ≠ i-1)
    (hp : j ≠ i+1) (t : Copies N m) :
    gapWall δ η b j (switchPerm m i t) = gapWall δ η b j t := by
  have h₁ : j+1 ≠ i := fun he => hm (eq_sub_of_add_eq he)
  have h₂ : j+1 ≠ i+1 := by simpa using h
  simp [gapWall,rawWall,readQ,readPsi,switchPerm,switchPair,h,hp,h₁,h₂]

variable [NeZero N] [NeZero m]

theorem gap_cancellation (δ η b : ℝ) (i j : ZMod N) (h : j ≠ i) (hm : j ≠ i-1)
    (hp : j ≠ i+1) :
    ∑ t : Copies N m, gapWall δ η b i t * gapWall δ η b j t = 0 := by
  have he := Equiv.sum_comp (switchPerm m i)
    (fun t => gapWall δ η b i t * gapWall δ η b j t)
  simp only [gap_reverse,gap_preserved δ η b h hm hp,neg_mul,Finset.sum_neg_distrib] at he
  linarith only [he]

omit [NeZero N] in
theorem gap_bounded (δ η b : ℝ) (i : ZMod N) (t : Copies N m) :
    |gapWall δ η b i t| ≤ envelope m δ η b := by
  unfold gapWall
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (rawWall_nonneg _ _ _ _ _)).trans
    (rawWall_bound _ _ _ _ _),(sub_le_self _ (rawWall_nonneg _ _ _ _ _)).trans
      (rawWall_bound _ _ _ _ _)⟩

theorem potential_variance (δ η b : ℝ) :
    2 * Fintype.card (Config N m) *
        ∑ c : Config N m, (potential δ η b c - average (potential (N := N) (m := m) δ η b))^2 ≤
      (N : ℝ)^2 * (N * (3 * (Fintype.card (Copies N m) * (envelope m δ η b)^2))) := by
  rw [← average_square]
  have he (t : Copies N m) : (potential δ η b t.1 - potential δ η b t.2)^2 =
      (N : ℝ)^2 * (∑ i, gapWall δ η b i t)^2 := by
    rw [potential_raw,potential_raw,← mul_sub,← Finset.sum_sub_distrib,mul_pow]
    rfl
  simp only [he,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (average_links (gap_bounded δ η b) (gap_cancellation δ η b)) (sq_nonneg _)

#print axioms Copies
#print axioms switchPair
#print axioms switch_twice
#print axioms switchPerm
#print axioms gapWall
#print axioms gap_reverse
#print axioms gap_preserved
#print axioms gap_cancellation
#print axioms gap_bounded
#print axioms potential_variance
end ADM.Gowdy.VolumeRotor

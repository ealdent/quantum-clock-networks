import GowdyVolumeMovingModel
import GowdyVolumeRotorPotential

/-! # Three consecutive coordinates on the kernel of V

The first-field labels at sites 0, 1 and 2 agree wherever a vector
in the kernel is nonzero. Changes to the second field preserve that
support property. No positivity of the second mesh is needed.
-/
noncomputable section
namespace ADM.Gowdy.VolumeConvex
open VolumeRotor VolumeMoving
open VolumeGraph (square spacing spacing_pos square_inner fixed diff)
open scoped InnerProductSpace
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxRecDepth 3400

variable {N m : ℕ} [NeZero N] [NeZero m]

/-- Agreement of the first field on the chosen three sites. -/
def Matched (c : Config N m) : Prop :=
  (c 0).1 = (c 1).1 ∧ (c 2).1 = (c 1).1

def Supported (x : Space N m) : Prop := ∀ c : Config N m, x c ≠ 0 → Matched c

omit [NeZero N] [NeZero m] in
theorem Supported.off {x : Space N m} (h : Supported x) {c : Config N m}
    (hc : ¬ Matched c) : x c = 0 := by
  by_contra he
  exact hc (h c he)

theorem potential_vanish {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : VolumeGraph.Lattice N E) {x : E}
    (hx : V L x = 0) (i : ZMod N) : diff L.q i x = 0 := by
  have he : (⟪x,V L x⟫_ℂ).re = 0 := by rw [hx,inner_zero_right,Complex.zero_re]
  have hp := (mul_pos (by positivity : 0 < 2*Real.pi) (spacing_pos N)).ne'
  rw [V,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul,
    ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum,mul_eq_zero,or_iff_right hp] at he
  simp only [VolumeMoving.potential,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,
    square_inner] at he
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).mp he i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hh).1)

variable {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar

theorem matched_of_potential (hd : δ ≠ 0) {x : Space N m} (hv : V A x = 0) :
    Supported x := by
  intro c hc
  have hq (i : ZMod N) : (c (i+1)).1 = (c i).1 := by
    have h := congrArg (fun y : Space N m => y c) (potential_vanish A hv i)
    change diff (A).q i x c = 0 at h
    rw [diff_q,diagonal_apply] at h
    have he := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hc)
    rw [edgeQ,mul_eq_zero,or_iff_right (inv_ne_zero (spacing_pos N).ne'),
      sub_eq_zero,readQ,readQ] at he
    exact ZMod.injective_valMinAbs (Int.cast_injective (mul_left_cancel₀ hd he))
  exact ⟨by simpa only [zero_add] using (hq 0).symm,
    by simpa only [one_add_one_eq_two] using hq 1⟩

theorem Supported.down {x : Space N m} (h : Supported x) (i : ZMod N) :
    Supported ((A).down i x) := by
  intro c hc
  exact h c fun hz => hc (by rw [down_apply,hz,mul_zero])

theorem Supported.second {x : Space N m} (h : Supported x) (i : ZMod N) :
    Supported ((A).M i x) := by
  intro c hc
  by_contra he
  have hzero (j : ZMod N) : ((kick i (0,1) : Config N m) j).1 = 0 := by
    rw [kick_apply]
    split <;> rfl
  have hp : ¬ Matched (c + kick i (0,1)) := by
    simpa only [Matched,Pi.add_apply,Prod.fst_add,hzero,add_zero] using he
  have hm : ¬ Matched (c - kick i (0,1)) := by
    simpa only [Matched,Pi.sub_apply,Prod.fst_sub,hzero,sub_zero] using he
  exact hc (by rw [M_apply,h.off hp,h.off hm,sub_self,mul_zero])

theorem Supported.second_square {x : Space N m} (h : Supported x) (i : ZMod N) :
    Supported (square ((A).down i * (A).M i) x) := by
  rw [square,star_mul,(down_sa δ η hbar i).star_eq,(M_sa δ η hbar i).star_eq,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  exact (((h.second i).down i).down i).second i

#print axioms Matched
#print axioms Supported
#print axioms Supported.off
#print axioms potential_vanish
#print axioms matched_of_potential
#print axioms Supported.down
#print axioms Supported.second
#print axioms Supported.second_square

end ADM.Gowdy.VolumeConvex

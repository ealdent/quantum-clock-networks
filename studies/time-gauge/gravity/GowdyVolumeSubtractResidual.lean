import GowdyVolumeSubtractMatrix

/-! # An obstruction independent of every scalar counterterm

The N probes are orthogonal coordinates. Their squared contributions add
on the full space even though the input and output are already spatially
invariant. This gives a factor √N in addition to the single-probe rate.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open VolumeRotor VolumeGraph VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 310000
set_option maxRecDepth 3200

variable {N m : ℕ} [NeZero N] [NeZero m]

omit [NeZero N] [NeZero m] in
theorem probe_injective (hm : 5 ≤ m) :
    Function.Injective (probe : ZMod N → Config N m) := by
  intro i j he
  by_contra hij
  have hz := congrArg (fun c : Config N m => (c i).1) he
  change ((probe i : Config N m) i).1 = ((probe j : Config N m) i).1 at hz
  rw [probe_at] at hz
  have hc : (2:ZMod m) = 0 := by simpa [probe,kick_apply,hij] using hz
  have ht : ((2:ℕ) : ZMod m) = 0 := by simpa using hc
  have hn := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) ((ZMod.natCast_eq_zero_iff _ _).mp ht)
  omega

theorem probes_lower (hm : 5 ≤ m) (y : Space N m) {z : ℂ} (he : ∀ i, y (probe i) = z) :
    Real.sqrt (N:ℝ) * ‖z‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),EuclideanSpace.norm_sq_eq]
  let S := Finset.univ.image (probe : ZMod N → Config N m)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun c _ _ => sq_nonneg ‖y c‖))
  unfold S
  rw [Finset.sum_image (probe_injective hm).injOn]
  simp only [he,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,le_refl]

variable (δ η hbar : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "v" => pinned N m δ η hbar

theorem pinned_transition (hm : 5 ≤ m) (k b : ℝ) (z : ℂ) (i : ZMod N) :
    ((full (physical A) k b v - z • v : fixed A) : Space N m) (probe i) =
      -((k⁻¹ * rate N δ hbar:ℝ):ℂ) := by
  rw [full,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,ham,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,Submodule.coe_sub,Submodule.coe_sub,Submodule.coe_add,
    Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
    physical_P,physical_C]
  change (P A (pin N m) + k⁻¹ • C A b (pin N m) - (3*k/4) • pin N m -
    z • pin N m) (probe i) = _
  rw [← Complex.coe_smul,← Complex.coe_smul,PiLp.sub_apply,PiLp.sub_apply,
    PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,PiLp.smul_apply,
    pin_C δ η hbar hm,pin_P δ η hbar hm,pin_probe hm i,Complex.ofReal_mul]
  simp only [smul_eq_mul,mul_zero,sub_zero,zero_add,mul_neg]

theorem pinned_lower (hm : 5 ≤ m) {k : ℝ} (hk : k ≠ 0) (b : ℝ) (z : ℂ) :
    Real.sqrt (N:ℝ) * rate N δ hbar ≤
      |k| * ‖full (physical A) k b v - z • v‖ := by
  have hl := probes_lower hm _ (pinned_transition (N := N) δ η hbar hm k b z)
  have hn : 0 ≤ rate N δ hbar := by unfold rate; positivity
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_nonneg hn] at hl
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (abs_nonneg k))
  field_simp

theorem counterterm_lower (hm : 5 ≤ m) (d : Cut (physical A))
    {k : ℝ} (hk : k ≠ 0) (b : ℝ) (z : ℂ) :
    Real.sqrt (N:ℝ) * rate N δ hbar ≤ |k| * ‖full d.model k b v - z • v‖ := by
  have he : full d.model k b v - z • v =
      full (physical A) k b v - (((d.amount b / k:ℝ):ℂ) + z) • v := by
    rw [full,full,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,d.ham_apply,
      add_smul]
    abel
  rw [he]
  exact pinned_lower δ η hbar hm hk b _

#print axioms probe_injective
#print axioms probes_lower
#print axioms pinned_transition
#print axioms pinned_lower
#print axioms counterterm_lower

end ADM.Gowdy.VolumeSubtract

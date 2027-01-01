import GowdyArealFourierBase
import GowdyProductKernel
import GowdyWeylGaussian

/-! # A common phase from the vacuum line alone

Only the norms of vacuum inputs are tested. For each pair of input
envelopes a countable dense set of scalar combinations yields a common
full-measure set. By continuity, the scalar can then be chosen separately
at each momentum. There is no condition on the orthogonal complement.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVOnly
open History MeasureTheory Filter
open ArealFourier (tensor tensor_ae tensor_sub)
open scoped InnerProductSpace
set_option maxHeartbeats 750000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {Ω : E} {R : Product.Op (Kin E)}

private theorem tensor_smul (Ω : E) (z : ℂ) (f : Weyl.H) :
    tensor (z • f) Ω = z • tensor f Ω :=
  map_smul (((ContinuousLinearMap.id ℂ ℂ).smulRight Ω).compLpL 2 volume) z f

theorem dependence_ae
    (hn : ∀ f : Weyl.H, ∀ᵐ k : ℝ, ‖R (tensor f Ω) k‖ = ‖f k‖) (f h : Weyl.H) :
    ∀ᵐ k : ℝ, ∀ z : ℂ, f k = z * h k → R (tensor f Ω) k = z • R (tensor h Ω) k := by
  let x := R (tensor f Ω)
  let y := R (tensor h Ω)
  have hd (z : ℂ) : ∀ᵐ k : ℝ, ‖x k - z • y k‖ = ‖f k - z * h k‖ := by
    have he := hn (f - z • h)
    rw [tensor_sub, tensor_smul, map_sub, map_smul] at he
    filter_upwards [he, Lp.coeFn_sub x (z • y), Lp.coeFn_smul z y,
      Lp.coeFn_sub f (z • h), Lp.coeFn_smul z h] with k hk h₁ h₂ h₃ h₄
    change ‖(x - z • y) k‖ = _ at hk
    rwa [h₁, h₃, Pi.sub_apply, Pi.sub_apply, h₂, h₄, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul] at hk
  let s := TopologicalSpace.denseSeq ℂ
  have hs : ∀ᵐ k : ℝ, ∀ n : ℕ, ‖x k - s n • y k‖ = ‖f k - s n * h k‖ :=
    ae_all_iff.mpr (fun n => hd (s n))
  filter_upwards [hs] with k hk
  intro z hz
  have he : ‖x k - z • y k‖ = ‖f k - z * h k‖ := by
    refine (TopologicalSpace.denseRange_denseSeq ℂ).induction_on
      (p := fun r => ‖x k - r • y k‖ = ‖f k - r * h k‖) z ?_ hk
    exact isClosed_eq (continuous_const.sub (continuous_id.smul continuous_const)).norm
      (continuous_const.sub (continuous_id.mul continuous_const)).norm
  rw [hz, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at he
  exact he

/-- Pointwise preservation of the norms on the vacuum line plus one
vacuum-line output with a full-support input fixes a common phase. -/
theorem phase_vacuum_test (hΩ : ‖Ω‖ = 1)
    (hn : ∀ f : Weyl.H, ∀ᵐ k : ℝ, ‖R (tensor f Ω) k‖ = ‖f k‖)
    {h g : Weyl.H} (hh : ∀ᵐ k : ℝ, h k ≠ 0) (ht : R (tensor h Ω) = tensor g Ω) :
    ∃ L : ℝ → ℂ, Measurable L ∧ (∀ k, ‖L k‖ = 1) ∧
      ∀ f : Weyl.H, ∀ᵐ k : ℝ, R (tensor f Ω) k = L k • tensor f Ω k := by
  classical
  let u (k : ℝ) := g k / h k
  have hu : Measurable u :=
    (Lp.stronglyMeasurable g).measurable.div (Lp.stronglyMeasurable h).measurable
  have he : ∀ᵐ k : ℝ, ‖u k‖ = 1 := by
    filter_upwards [hh, hn h, tensor_ae g Ω] with k hk h₁ h₂
    rw [ht, h₂, norm_smul, hΩ, mul_one] at h₁
    unfold u
    rw [norm_div, h₁, div_self (norm_ne_zero_iff.mpr hk)]
  let L (k : ℝ) := if ‖u k‖ = 1 then u k else 1
  refine ⟨L, Measurable.ite (measurableSet_eq_fun hu.norm measurable_const) hu
    measurable_const, ?_, ?_⟩
  · intro k
    unfold L
    split
    · assumption
    exact norm_one
  intro f
  filter_upwards [hh, he, dependence_ae hn f h, tensor_ae f Ω, tensor_ae g Ω]
    with k hk h₀ hd h₁ h₂
  have hl : L k = g k / h k := if_pos h₀
  rw [hd (f k / h k) (div_mul_cancel₀ _ hk).symm, ht, h₂, h₁, hl, smul_smul, smul_smul]
  congr 1
  ring

theorem phase_vacuum_strong (hΩ : ‖Ω‖ = 1)
    (ht : ∀ f : Weyl.H, ∃ g : Weyl.H, R (tensor f Ω) = tensor g Ω ∧
      ∀ᵐ k : ℝ, ‖f k‖ = ‖g k‖) :
    ∃ L : ℝ → ℂ, Measurable L ∧ (∀ k, ‖L k‖ = 1) ∧
      ∀ f : Weyl.H, ∀ᵐ k : ℝ, R (tensor f Ω) k = L k • tensor f Ω k := by
  obtain ⟨g,hg,_⟩ := ht Weyl.vacuum
  refine phase_vacuum_test hΩ ?_ Weyl.vacuum_ne hg
  intro f
  obtain ⟨y,hy,hn⟩ := ht f
  filter_upwards [tensor_ae y Ω, hn] with k hk he
  rw [hy, hk, norm_smul, hΩ, mul_one, he]

theorem phase_vacuum (hΩ : ‖Ω‖ = 1)
    (ht : ∀ f : Weyl.H, ∃ g : Weyl.H, R (tensor f Ω) = tensor g Ω ∧
      ∀ᵐ k : ℝ, ‖f k‖ = ‖g k‖) :
    ∃ L : ℝ → ℂ, (∀ᵐ k : ℝ, ‖L k‖ = 1) ∧
      ∀ f : Weyl.H, ∀ᵐ k : ℝ, R (tensor f Ω) k = L k • tensor f Ω k := by
  obtain ⟨L,_,hL,hh⟩ := phase_vacuum_strong hΩ ht
  exact ⟨L, Eventually.of_forall hL, hh⟩

#print axioms dependence_ae
#print axioms phase_vacuum_test
#print axioms phase_vacuum_strong
#print axioms phase_vacuum

end ADM.Gowdy.VolumeUVOnly

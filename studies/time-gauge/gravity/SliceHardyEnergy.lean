import SliceHardyEnergyFormula
import SliceHardyGroup
import SliceFloor

/-! # Strictly positive expectations on the positive-frequency space
and no normalizable eigenvectors of its translation generator -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter MeasureTheory Gowdy.Weyl
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

open GroupLaw
variable {x w : Space}

theorem velocity_embed (hd : HasDerivAt (fun s => flow s x) w 0) :
    HasDerivAt (fun s => Shift.U s (embed x)) (embed w) 0 :=
  (embed.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd

/-- The lower edge cannot be reached at any instant. -/
theorem attain_pos {t e : ℝ} (h : Attains flow t e) : 0 < e := by
  obtain ⟨y,v,hy,hd,rfl⟩ := h
  have h₀ : HasDerivAt (fun s => flow s (flow t y)) v 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
    simpa only [zero_add,add_zero,← ContinuousLinearMap.mul_apply, ← group.add,add_comm _ t] using hd
  have hn : embed (flow t y) ≠ 0 := by
    rw [← norm_ne_zero_iff,intertwine,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,hy]
    exact one_ne_zero
  rw [← embed.inner_map_map (flow t y) v]
  exact energy_pos ((mem_iff _).mp (flow t y).property) (velocity_embed h₀) hn

theorem floor : Lower flow 0 :=
  group.lower_iff.mpr fun _ h => (attain_pos h).le

theorem miss : ¬ Attains flow 0 (-1) := fun h => (by norm_num : ¬ (0:ℝ) < -1) (attain_pos h)

theorem miss_zero (t : ℝ) : ¬ Attains flow t 0 := fun h => (lt_irrefl _ (attain_pos h))

/-- Every putative energy eigenvector would have Fourier support in a singleton. -/
theorem no_eigen (y : ↥(domain flow)) (e : ℝ)
    (h : energy flow y = (e:ℂ) • y.val) : y.val = 0 := by
  have hd : HasDerivAt (fun s => flow s y.val) (GroupLaw.velocity flow y) 0 := domain_deriv y
  have he := fourier_velocity (velocity_embed hd)
  rw [GroupLaw.velocity_eq,h,map_smul,map_smul,map_smul,map_smul] at he
  have h₀ : ∀ᵐ r : ℝ ∂volume, r ≠ e := by rw [ae_iff]; simp
  apply embed.injective
  apply fourier.injective
  rw [map_zero,map_zero]
  let z := fourier (embed y.val)
  apply Lp.ext
  filter_upwards [he,h₀,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ),
    Lp.coeFn_smul (-Complex.I) ((e:ℂ) • z),Lp.coeFn_smul (e:ℂ) z] with r hr hn hz hs ht
  change ((-Complex.I) • (e:ℂ) • z) r = -Complex.I * r * z r at hr
  rw [hs,Pi.smul_apply,ht,Pi.smul_apply,smul_eq_mul,smul_eq_mul, mul_assoc] at hr
  rw [hz]
  exact (mul_eq_mul_right_iff.mp (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hr)).resolve_left
    (fun h' => hn (Complex.ofReal_injective h'.symm))

#print axioms velocity_embed
#print axioms attain_pos
#print axioms floor
#print axioms miss
#print axioms miss_zero
#print axioms no_eigen
end ADM.Slice.Hardy

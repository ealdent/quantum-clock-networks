import SplitOrbitLoopBase

/-! # A phase-independent detector for motion of the orbit coordinate -/
noncomputable section
namespace ADM.Split.Finite.GNS.Orbit.Loop
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace Asymptotics
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

/-- Square root of the probability density on the boost coordinate
for a unit vector. No normalization is needed for the estimates. -/
def profile (v : H) : Lp ℝ 2 (volume : Measure ℝ) :=
  lipschitzWith_one_norm.compLp norm_zero v

theorem profile_ae (v : H) :
    ∀ᵐ s ∂(volume : Measure ℝ), profile v s = ‖v s‖ :=
  lipschitzWith_one_norm.coeFn_compLp norm_zero v

theorem profile_le (v w : H) : dist (profile v) (profile w) ≤ dist v w := by
  simpa only [NNReal.coe_one, one_mul] using
    ((show LipschitzWith 1 profile from
      lipschitzWith_one_norm.lipschitzWith_compLp norm_zero).dist_le_mul v w)

theorem profile_continuous : Continuous profile := by
  exact (show LipschitzWith 1 profile from
    lipschitzWith_one_norm.lipschitzWith_compLp norm_zero).continuous

theorem profile_R (f : TorusSpace.R) (v : H) : profile (R f v) = profile v := by
  apply Lp.ext
  filter_upwards [profile_ae (R f v), profile_ae v, R_ae f v] with s h₁ h₂ h₃
  rw [h₁, h₂, h₃, LinearIsometryEquiv.norm_map]

theorem profile_phase {c : ℂ} (hc : ‖c‖ = 1) (v : H) : profile (c • v) = profile v := by
  apply Lp.ext
  filter_upwards [profile_ae (c • v), profile_ae v, Lp.coeFn_smul c v] with s h₁ h₂ h₃
  rw [h₁, h₂, h₃, Pi.smul_apply, norm_smul, hc, one_mul]

theorem profile_U (t : ℝ) (v : H) :
    profile (U t v) = Lp.compMeasurePreservingₗᵢ ℝ (fun s => s - t)
      (measurePreserving_sub_right volume t) (profile v) := by
  apply Lp.ext
  filter_upwards [profile_ae (U t v), U_ae t v,
    Lp.coeFn_compMeasurePreserving (profile v) (measurePreserving_sub_right volume t),
    (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae (profile_ae v)]
    with s h₁ h₂ h₃ h₄
  exact (h₁.trans (congrArg norm h₂)).trans (h₃.trans h₄).symm

theorem profile_dist_U (t : ℝ) (v w : H) :
    dist (profile (U t v)) (profile (U t w)) = dist (profile v) (profile w) := by
  rw [profile_U, profile_U]
  exact (Lp.compMeasurePreservingₗᵢ ℝ (fun s : ℝ => s - t)
    (measurePreserving_sub_right volume t)).isometry.dist_eq _ _

/-- A bounded, strictly increasing test function detects translation of
every nonzero finite positive density, without any moment assumption. -/
private theorem no_period {t : ℝ} (ht : 0 < t) (v : H)
    (hp : profile (U t v) = profile v) : v = 0 := by
  let r : ℝ → ℝ := fun s => ‖v s‖ ^ 2
  have hr : Integrable r := (memLp_two_iff_integrable_sq_norm (Lp.memLp v).1).mp (Lp.memLp v)
  have he : ∀ᵐ s ∂(volume : Measure ℝ), r (s-t) = r s := by
    have hu := profile_ae (U t v)
    rw [hp] at hu
    filter_upwards [hu, profile_ae v, U_ae t v] with s h₁ h₂ h₃
    simp only [r, ← h₃, ← h₁, h₂]
  have hi (f : ℝ → ℝ) (hf : Continuous f) :
      Integrable (fun s => Real.arctan (f s) * r s) := by
    refine hr.bdd_mul (Real.continuous_arctan.comp hf).aestronglyMeasurable
      ⟨Real.pi/2, fun s => ?_⟩
    exact Real.norm_eq_abs _ ▸ abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,
      (Real.arctan_lt_pi_div_two _).le⟩
  have hI : (∫ s, Real.arctan (s-t) * r s) = ∫ s, Real.arctan s * r s := by
    refine Eq.trans ?_ (integral_sub_right_eq_self (μ := volume)
      (fun s => Real.arctan s * r s) t)
    exact integral_congr_ae (he.mono fun s h => congrArg (Real.arctan (s-t) * ·) h.symm)
  have h₁ := hi (fun s => s) continuous_id
  have h₂ := hi (fun s => s-t) (continuous_id.sub continuous_const)
  have h₃ (s : ℝ) : 0 < Real.arctan s - Real.arctan (s-t) :=
    sub_pos.mpr (Real.arctan_strictMono (sub_lt_self _ ht))
  have h₄ : 0 ≤ᵐ[volume] (fun s : ℝ => Real.arctan s * r s - Real.arctan (s-t) * r s) := by
    filter_upwards with s
    change 0 ≤ _ - _
    rw [← sub_mul]
    exact mul_nonneg (h₃ s).le (sq_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae h₄ (h₁.sub h₂)).mp
    (by rw [integral_sub h₁ h₂, hI, sub_self])
  apply Lp.ext
  filter_upwards [hz, Lp.coeFn_zero K 2 (volume : Measure ℝ)] with s hs hs₀
  change Real.arctan s * r s - Real.arctan (s-t) * r s = 0 at hs
  rw [← sub_mul] at hs
  rw [hs₀, Pi.zero_apply]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hs).resolve_left (h₃ s).ne'))

theorem profile_fixed_zero {t : ℝ} (ht : t ≠ 0) (v : H)
    (hp : profile (U t v) = profile v) : v = 0 := by
  rcases ht.lt_or_gt with ht | ht
  · apply no_period (neg_pos.mpr ht) v
    apply dist_eq_zero.mp
    rw [← profile_dist_U t, ← U_add, add_neg_cancel, U_zero, hp, dist_self]
  exact no_period ht v hp

theorem profile_dist_pos {t : ℝ} (ht : t ≠ 0) {v : H} (hv : v ≠ 0) :
    0 < dist (profile (U t v)) (profile v) :=
  dist_pos.mpr fun h => hv (profile_fixed_zero ht v h)

theorem U_fixed_zero {t : ℝ} (ht : t ≠ 0) (v : H) (h : U t v = v) : v = 0 :=
  profile_fixed_zero ht v (congrArg profile h)

#print axioms profile
#print axioms profile_ae
#print axioms profile_le
#print axioms profile_continuous
#print axioms profile_R
#print axioms profile_phase
#print axioms profile_U
#print axioms profile_dist_U
#print axioms profile_fixed_zero
#print axioms profile_dist_pos
#print axioms U_fixed_zero

end ADM.Split.Finite.GNS.Orbit.Loop

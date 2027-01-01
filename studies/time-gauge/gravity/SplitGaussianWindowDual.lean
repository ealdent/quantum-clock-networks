import SplitGaussianWindowUniform

/-! # Vector time averages with arbitrary measurable rephasing -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Finset Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
variable {β κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {s e τ : ℕ → ℝ} {t : ℝ}
  {U : ℕ → ℝ → Slice.Pair.Op H}

variable {R D η : ℝ} {n : ℕ} {K : Set H}

variable {a b : ℝ}

private theorem mean_sq_bound {f : ℝ → ℂ} {g : ℝ → ℝ} (hab : a < b) (hg : Continuous g)
    (h : ∀ t, ‖f t‖ ≤ g t) :
    (‖∫ t in a..b, f t‖ / (b-a))^2 ≤ (∫ t in a..b, (g t)^2) / (b-a) := by
  have hd := sub_pos.mpr hab
  let m := (∫ t in a..b, g t) / (b-a)
  have h₁ : ‖∫ t in a..b, f t‖ / (b-a) ≤ m :=
    div_le_div_of_nonneg_right (intervalIntegral.norm_integral_le_of_norm_le hab.le
      (Eventually.of_forall fun t _ => h t) (hg.intervalIntegrable _ _)) hd.le
  have h₂ : (∫ t in a..b, (2*m)*g t) ≤ ∫ t in a..b, (g t)^2 + m^2 := by
    refine intervalIntegral.integral_mono_on hab.le ((hg.intervalIntegrable a b).const_mul _)
      (((hg.pow 2).intervalIntegrable a b).add intervalIntegrable_const) ?_
    intro t _
    nlinarith only [sq_nonneg (g t - m)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((hg.pow 2).intervalIntegrable a b) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at h₂
  refine (pow_le_pow_left₀ (by positivity) h₁ 2).trans ((le_div_iff₀ hd).mpr ?_)
  rw [show (∫ t in a..b, g t) = m * (b-a) from (div_mul_cancel₀ _ hd.ne').symm] at h₂
  linarith only [h₂]

variable [CompleteSpace H] {W : ℝ → Slice.Pair.Op H} {α : ℝ → ℂ}

/-- Weighted time average of a single orbit. -/
def coherent_mean (W : ℝ → Slice.Pair.Op H) (v : H) (a b : ℝ) (α : ℝ → ℂ) : H :=
  mean (fun t => α t • W t v) a b

theorem coherent_dual (hw : Slice.GroupLaw W) (hab : a < b) (v y : H)
    (hm : Measurable α) (hn : ∀ t, ‖α t‖ ≤ 1) :
    ‖⟪y,coherent_mean W v a b α⟫_ℂ‖^2 ≤ window W v y (-b) (-a) := by
  let f := fun t => α t • W t v
  let g := fun t => ‖⟪v,W (-t) y⟫_ℂ‖
  have hc (w : H) : Continuous (fun t => W t w) :=
    hw.joint.comp (continuous_id.prodMk continuous_const)
  have hg : Continuous g := (continuous_const.inner (𝕜:=ℂ) ((hc y).comp continuous_neg)).norm
  have hi : IntervalIntegrable f volume a b := by
    have hh : IntervalIntegrable α volume a b :=
      (intervalIntegrable_const (c:=(1:ℝ))).mono_fun' hm.aestronglyMeasurable
        (Eventually.of_forall hn)
    exact hh.smul_continuousOn (hc v).continuousOn
  have h (t : ℝ) : ‖⟪y,f t⟫_ℂ‖ ≤ g t := by
    unfold f g
    rw [inner_smul_right,norm_mul,←inner_conj_symm y (W t v),Complex.norm_conj,
      ←hw.reverse_inner,neg_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (hn _)
  have he : ⟪y,(∫ t in a..b, f t)⟫_ℂ = ∫ t in a..b, ⟪y,f t⟫_ℂ :=
    ((innerSL ℂ y).intervalIntegral_comp_comm hi).symm
  change ‖⟪y,((b-a:ℝ):ℂ)⁻¹ • (∫ t in a..b, f t)⟫_ℂ‖^2 ≤ _
  rw [inner_smul_right,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hab),he,mul_comm,←div_eq_mul_inv,window,neg_sub_neg,
    ←intervalIntegral.integral_comp_neg]
  exact mean_sq_bound hab hg h

theorem Generates.coherent_uniform (hu : Generates J A e U) (hJ : Realizes J)
    (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j) (h : GaussianMoments (rescale s A) V)
    (hV : 0 < V) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∀ᶠ j in atTop, ∀ a b : ℝ, L ≤ (b-a)*s j →
      ∀ v ∈ K, ∀ α : ℝ → ℂ, Measurable α → (∀ t, ‖α t‖ ≤ 1) →
        ‖coherent_mean (U j) v a b α‖ ≤ ε := by
  obtain ⟨L,hL,hg⟩ := hu.window_uniform hJ ha hs h hV hK (pow_pos hε 2)
  refine ⟨L,hL,?_⟩
  filter_upwards [hg] with j hj a b hab v hv α hm hn
  have hab' := sub_pos.mp (pos_of_mul_pos_left (hL.trans_le hab) (hs j).le)
  let z := coherent_mean (U j) v a b α
  have hh := (coherent_dual (hu.law j) hab' v z hm hn).trans
    (hj (-b) (-a) (by rwa [neg_sub_neg]) v hv z)
  change ‖⟪z,z⟫_ℂ‖^2 ≤ ε^2 * ‖z‖^2 at hh
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq
    (‖z‖^2)] at hh
  change ‖z‖ ≤ ε
  by_cases hz : z = 0
  · rw [hz,norm_zero]; exact hε.le
  have hp : 0 < ‖z‖^2 := pow_pos (norm_pos_iff.mpr hz) 2
  exact (sq_le_sq₀ (norm_nonneg _) hε.le).mp (le_of_mul_le_mul_right hh hp)

#print axioms coherent_mean
#print axioms coherent_dual
#print axioms Generates.coherent_uniform
end ADM.SplitWick.Recovery

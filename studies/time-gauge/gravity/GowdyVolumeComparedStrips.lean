import GowdyVolumeComparedProfile

/-! # Comparison on both unbounded strips

Local uniform control of the action suffices for all volume thresholds.
The reverse strip then follows from monotonicity in log area and the
limiting tails at its two finite endpoints. -/

noncomputable section
namespace ADM.Gowdy.VolumeCompared
open VolumeSharp VolumePack VolumeFlow VolumeEscape History
open Filter Set MeasureTheory VolumeGraph VolumeRotor VolumeTrial VolumeSubtract
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {D h : ℝ} {F G : Plane → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
  {X Y : ℕ → Plane → ℝ} {H : ℕ → ℝ → ℝ}

theorem bounded_area (hs : Tendsto s atTop atTop)
    (hX : VolumeLimit.Limit D X F)
    (hc : Continuous f) (hu : TendstoLocallyUniformly H f atTop)
    (he : ∀ n b c d, |Y n (b,c) - X n (b,c+d)| ≤
      2 * |H n b| / s n + |H n b - d| / (2*Real.pi))
    (hh : 0 ≤ h) :
    TendstoUniformlyOn Y (translated F f) atTop {p : Plane | |p.1| ≤ h} := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -h) (b := h)).exists_bound_of_continuousOn
    hc.continuousOn
  have h₀ : Tendsto (fun i => 2*(M+1)/s i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have h₁ := tendstoLocallyUniformly_iff_forall_isCompact.mp hu (Icc (-h) h) isCompact_Icc
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hπ : 0 < 2*Real.pi := by positivity
  have hp : 0 < ε/3 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hX.uniform h hh) _ hp,
    h₀.eventually_lt_const hp,hs.eventually (eventually_ge_atTop 0),
    Metric.tendstoUniformlyOn_iff.mp h₁ (min 1 (ε/3*(2*Real.pi))) (by positivity)]
    with n hn h₂ h₃ h₄ p hp
  obtain ⟨b,c⟩ := p
  change |b| ≤ h at hp
  have hI : b ∈ Icc (-h) h := abs_le.mp hp
  have hm : |f b| ≤ M := by simpa only [Real.norm_eq_abs] using hM b hI
  have ht := h₄ b hI
  rw [dist_comm,Real.dist_eq,lt_min_iff] at ht
  have h₅ : |H n b| ≤ M+1 := by
    exact (abs_le.mpr (by constructor <;> linarith only [abs_le.mp hm,abs_lt.mp ht.1]))
  have h₆ := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℝ) ≤ 2)) h₃).trans_lt h₂
  have h₇ := (div_lt_iff₀ hπ).mpr ht.2
  refine (dist_triangle _ (X n (b,c+f b)) _).trans_lt ?_
  rw [dist_comm (X n _),Real.dist_eq (Y n _)]
  have h₈ := (he n b c (f b)).trans_lt (add_lt_add h₆ h₇)
  have h₉ : dist (translated F f (b,c)) (X n (b,c+f b)) < ε/3 :=
    hn (b,c+f b) (Or.inl hp)
  linarith only [h₈,h₉]

theorem both_strips (hG : Profile D G) (hp : ∀ i p, Y i p ∈ Icc 0 1)
    (hm : ∀ i (a b c : ℝ), a ≤ b → Y i (b,c) ≤ Y i (a,c))
    (hu : ∀ r : ℝ, 0 ≤ r → TendstoUniformlyOn Y G atTop {p : Plane | |p.1| ≤ r})
    (hh : 0 ≤ h) :
    TendstoUniformlyOn Y G atTop {p : Plane | |p.1| ≤ h ∨ |p.2| ≤ h} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have he : 0 < ε/2 := by positivity
  obtain ⟨L,hL,hW⟩ := VolumeLimit.area_window (D := D) hh he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu (max h L)
    (hh.trans (le_max_left _ _))) _ he] with i hi p hmem
  by_cases hb : |p.1| ≤ max h L
  · exact (hi p hb).trans (half_lt_self hε)
  have hc := Or.resolve_left hmem (fun ht => hb (ht.trans (le_max_left _ _)))
  have hl : L < |p.1| := (le_max_right h L).trans_lt (lt_of_not_ge hb)
  obtain ⟨h₁,h₂⟩ := hW G hG p hc
  obtain ⟨g₁,g₂⟩ := hG.prob p
  obtain ⟨y₁,y₂⟩ := hp i p
  rw [Real.dist_eq,abs_lt]
  rcases lt_abs.mp hl with h'|h'
  · have h₃ := hi (L,p.2) (show |L| ≤ max h L by rw [abs_of_pos hL]; exact le_max_right _ _)
    rw [Real.dist_eq,abs_lt] at h₃
    have h₄ := (hW G hG (L,p.2) hc).2 le_rfl
    have h₅ : Y i p ≤ Y i (L,p.2) := hm i _ _ _ h'.le
    constructor <;> linarith only [h₃,h₄,h₅,h₂ h'.le,g₁,y₁]
  · have h' : p.1 ≤ -L := by linarith only [h']
    have h₃ := hi (-L,p.2) (show |-L| ≤ max h L by
      rw [abs_neg,abs_of_pos hL]; exact le_max_right _ _)
    rw [Real.dist_eq,abs_lt] at h₃
    have h₄ := (hW G hG (-L,p.2) hc).1 le_rfl
    have h₅ : Y i (-L,p.2) ≤ Y i p := hm i _ _ _ h'
    constructor <;> linarith only [h₃,h₄,h₅,h₁ h',g₂,y₂]

#print axioms bounded_area
#print axioms both_strips

end ADM.Gowdy.VolumeCompared

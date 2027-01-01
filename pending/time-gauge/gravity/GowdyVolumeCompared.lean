import GowdyVolumeComparedJoint

/-! # Observable consequences of the common rotor limit

Maximal subtraction translates each limiting volume CDF by a strictly
increasing amount. Both physical area and volume laws remain normalized.
The original law obeys a cone improved by the integrated limiting rate. -/

noncomputable section
namespace ADM.Gowdy.VolumeCompared
open VolumeSharp VolumePack VolumeFlow VolumeEscape History
open Filter Set MeasureTheory VolumeGraph VolumeRotor VolumeTrial VolumeSubtract
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
open VolumeCrossing

variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ n, NeZero (N n)] [∀ n, NeZero (m n)]
  {φ : ℕ → ℕ} {F : Plane → ℝ} {K : VolumeKernel.Kernel} {f g : ℝ → ℝ}
  {a b : ℝ}

namespace Joint

variable (h : Joint N m δ η hbar φ F K f g)

include h

theorem volume_dist (b : ℝ) :
    VolumeLimit.Distribution (fun c => F (b,c+f b)) :=
  VolumeLimit.volume_dist h.controls (cost_pos _ _).le b

theorem area_dist (c : ℝ) :
    VolumeLimit.Distribution (fun b => 1 - F (b,c+f b)) :=
  VolumeLimit.area_dist h.controls c

theorem volume_uniform (b : ℝ) :
    TendstoUniformly
      (fun n c => subtracted (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar (b,c))
      (fun c => F (b,c+f b)) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.uniform |b| (abs_nonneg _)) _ hε]
    with n hn c
  exact hn (b,c) (Or.inl le_rfl)

/-- Convergence of the actual crossing CDF, uniform in the area threshold. -/
theorem area_uniform (c : ℝ) :
    TendstoUniformly
      (fun n b =>
        ((crossing (rotorCut (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar).model c).μ
          (input (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)).real (Iic b))
      (fun b => 1 - F (b,c+f b)) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.uniform |c| (abs_nonneg _)) _ hε]
    with n hn b
  rw [reverse_law _ (normalized _ _ _ _ _),dist_sub_left]
  exact hn (b,c) (Or.inr le_rfl)

theorem later_gain (hb : 0 < b) :
    (∀ c, F (b,c) ≤ translated F f (b,c)) ∧
      ∃ c : ℝ, F (b,c) < translated F f (b,c) := by
  have hf : 0 < f b := h.floor.zero.symm.trans_lt (h.floor.strict hb)
  exact ⟨fun c => (VolumeLimit.volume_dist h.observed.law.controls (cost_pos _ _).le b).mono
    (le_add_of_nonneg_right hf.le),later (cost_pos _ _).le h.observed.law.controls hf⟩

theorem earlier_loss (hb : b < 0) :
    (∀ c, translated F f (b,c) ≤ F (b,c)) ∧
      ∃ c : ℝ, translated F f (b,c) < F (b,c) := by
  have hf : f b < 0 := (h.floor.strict hb).trans_eq h.floor.zero
  exact ⟨fun c => (VolumeLimit.volume_dist h.observed.law.controls (cost_pos _ _).le b).mono
    (add_le_of_nonpos_right hf.le),earlier (cost_pos _ _).le h.observed.law.controls hf⟩

theorem distinct (hb : b ≠ 0) :
    ∃ c : ℝ, translated F f (b,c) ≠ F (b,c) := by
  rcases lt_or_gt_of_ne hb with ht|ht
  · obtain ⟨c,hc⟩ := (h.earlier_loss ht).2
    exact ⟨c,hc.ne⟩
  · obtain ⟨c,hc⟩ := (h.later_gain ht).2
    exact ⟨c,hc.ne'⟩

theorem volume_ne (hb : b ≠ 0) :
    (h.volume_dist b).μ ≠
      (VolumeLimit.volume_dist h.observed.law.controls (cost_pos _ _).le b).μ := by
  obtain ⟨c,hc⟩ := h.distinct hb
  intro he
  have hx := (h.volume_dist b).at_most c
  rw [he,(VolumeLimit.volume_dist h.observed.law.controls (cost_pos _ _).le b).at_most] at hx
  exact hc hx.symm

theorem cone (hab : a ≤ b) {c d : ℝ} (hd : d ≤ c + 3/4*(b-a)) :
    F (b,d+f b) ≤ F (a,c+f a) :=
  h.controls.cone hab hd

/-- The maximal floor contributes its whole integrated rate to the
forward lower speed of the clock before subtraction. -/
theorem integrated_cone (hab : a ≤ b) (c : ℝ) :
    F (b,c + 3/4*(b-a) + (f b - f a)) ≤ F (a,c) := by
  have hx := h.cone hab (show c-f a+3/4*(b-a) ≤ c-f a+3/4*(b-a) from le_rfl)
  rwa [sub_add_cancel,show c-f a+3/4*(b-a)+f b = c+3/4*(b-a)+(f b-f a) by ring] at hx

theorem rate_cone (hab : a ≤ b) (c : ℝ) :
    F (b,c + (3/4+g a)*(b-a)) ≤ F (a,c) := by
  apply le_trans _ (h.integrated_cone hab c)
  apply (VolumeLimit.volume_dist h.observed.law.controls (cost_pos _ _).le b).mono
  linarith only [(h.floor.secant hab).1]

/-- A further common extraction preserves both readings and their
identification with the same kernel and action. -/
theorem along {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    Joint N m δ η hbar (φ ∘ ψ) F K f g := by
  refine ⟨⟨⟨VolumeKernel.sublimit h.observed.law hψ,?_,h.observed.data⟩,
    h.observed.windows,?_,h.observed.moving⟩,h.floor.along hψ,h.controls,
    fun p => (h.pointwise p).comp hψ.tendsto_atTop,?_⟩
  · apply Metric.tendstoLocallyUniformly_iff.mpr
    intro ε hε x
    obtain ⟨S,hS,he⟩ := Metric.tendstoLocallyUniformly_iff.mp h.observed.overlap ε hε x
    exact ⟨S,hS,hψ.tendsto_atTop.eventually he⟩
  · intro r
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    exact hψ.tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.mp (h.observed.densities r) ε hε)
  · intro r hr
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    exact hψ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (h.uniform r hr) ε hε)

end Joint

#print axioms Joint.observed
#print axioms Joint.floor
#print axioms Joint.controls
#print axioms Joint.pointwise
#print axioms Joint.uniform
#print axioms Joint.volume_dist
#print axioms Joint.area_dist
#print axioms Joint.volume_uniform
#print axioms Joint.area_uniform
#print axioms Joint.later_gain
#print axioms Joint.earlier_loss
#print axioms Joint.distinct
#print axioms Joint.volume_ne
#print axioms Joint.cone
#print axioms Joint.integrated_cone
#print axioms Joint.rate_cone
#print axioms Joint.along

end ADM.Gowdy.VolumeCompared

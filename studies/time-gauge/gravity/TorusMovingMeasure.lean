import TorusMotionFlowMeasure
import TorusOsgoodCompact

/-! # A single finite measurement for a calibrated pointer and its continuous readouts -/
noncomputable section
namespace ADM.Quantum.Motion.Moving.OneShot
open Filter Set
open scoped Topology InnerProductSpace
open AntiWick.Infinite (End neutral)
open Osgood Osgood.Pair
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {T t η ε : ℝ} {f g : ℝ → ℝ} {n : ℕ} {K : End} {x : ↥neutral}

/-- Fix a tolerance for both outputs. Compactness and injectivity give a common
input tolerance for every true time, even if the pointer has zero derivative. -/
theorem decode_radius (hT : 0 ≤ T) (hf : ContinuousOn f (Icc (-T) T))
    (hi : InjOn f (Icc (-T) T)) (hg : ContinuousOn g (Icc (-T) T)) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ T → ∀ y : ℝ, |y - f t| < δ →
      |Readout.decode T f y - t| < η ∧ |g (Readout.decode T f y) - g t| < η := by
  let J := Icc (-T) T
  let F := fun p : ℝ × ℝ => |f p.1 - f p.2|
  let U := fun p : ℝ × ℝ => |p.1 - p.2| + |g p.1 - g p.2|
  have hF : ContinuousOn F (J ×ˢ J) :=
    (continuous_fst.sub continuous_snd).abs.comp_continuousOn (hf.prodMap hf)
  have hU : ContinuousOn U (J ×ˢ J) :=
    (continuous_fst.sub continuous_snd).abs.continuousOn.add
      ((continuous_fst.sub continuous_snd).abs.comp_continuousOn (hg.prodMap hg))
  have hzero : ∀ p ∈ J ×ˢ J, F p = 0 → U p = 0 := by
    intro p hp he
    have e : p.1 = p.2 := hi hp.1 hp.2 (sub_eq_zero.mp (abs_eq_zero.mp he))
    simp [U,e]
  obtain ⟨δ,hδ,hmod⟩ := compact_modulus (isCompact_Icc.prod isCompact_Icc) hF hU
    (fun _ _ => abs_nonneg _) hzero (η/2) (half_pos hη)
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro r hr y hy
  let v := Readout.decode T f y
  obtain ⟨hv,hclose⟩ := Readout.decode_spec hT hf y
  have hfv : |f v - y| ≤ |y - f r| := (hclose r hr).trans_eq (abs_sub_comm _ _)
  have hdiff : |f v - f r| < δ := by
    linarith only [hfv,hy,abs_sub_le (f v) y (f r)]
  have hj := ((le_abs_self _).trans
    (hmod (v,r) ⟨abs_le.mp hv,abs_le.mp hr⟩ hdiff)).trans_lt (half_lt_self hη)
  change |v - r| + |g v - g r| < η at hj
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hj,
    lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hj⟩

/-- A single table independent of the unknown time, readout and tolerance. -/
def report (T : ℝ) (f : ℝ → ℝ) (n : ℕ) (k : Fin (n+1)) : ℝ :=
  Readout.decode T f (Sample.raw n k)

theorem report_inside (hT : 0 ≤ T) (hf : ContinuousOn f (Icc (-T) T))
    (n : ℕ) (k : Fin (n+1)) : |report T f n k| ≤ T :=
  (Readout.decode_spec hT hf _).1

def bad (T : ℝ) (f g : ℝ → ℝ) (n : ℕ) (t η : ℝ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun k =>
    η ≤ |report T f n k - t| ∨ η ≤ |g (report T f n k) - g t|

def failure (T : ℝ) (f g : ℝ → ℝ) (K : End) (n : ℕ) (x : ↥neutral) (t η : ℝ) : ℝ :=
  Sample.ev x (Sample.event K n (bad T f g n t η))

theorem born (T : ℝ) (f g : ℝ → ℝ) (K : End) (n : ℕ) (x : ↥neutral) (t η : ℝ) :
    failure T f g K n x t η =
      ∑ k ∈ bad T f g n t η, (⟪x,Sample.measurement K n k x⟫_ℂ).re :=
  Sample.event_born _ _ _ _

theorem failure_range (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hx : ‖x‖ = 1)
    (T : ℝ) (f g : ℝ → ℝ) (n : ℕ) (t η : ℝ) :
    failure T f g K n x t η ∈ Icc 0 1 := by
  simpa only [hx,one_pow] using Sample.event_range ha hc n x (bad T f g n t η)

/-- The same constant works at every resolution and for every state: each
bad bin has squared raw error at least δ². -/
theorem failure_bound (hT : 0 ≤ T) (hf : ContinuousOn f (Icc (-T) T))
    (hi : InjOn f (Icc (-T) T)) (hg : ContinuousOn g (Icc (-T) T)) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {K : End} {n : ℕ} {x : ↥neutral} {t : ℝ},
      IsSelfAdjoint K → ‖K‖ ≤ 1 → 0 < n → ‖x‖ = 1 → |t| ≤ T →
      δ^2 * failure T f g K n x t η ≤ ‖K x - (f t:ℂ) • x‖^2 + 1/(n:ℝ) := by
  obtain ⟨δ,hδ,hmod⟩ := decode_radius hT hf hi hg hη
  refine ⟨δ,hδ,?_⟩
  intro K n x t ha hc hn hx ht
  refine le_trans ?_ (Sample.loss_bound ha hn hx (f t))
  rw [born,Finset.mul_sum,Sample.loss]
  refine (Finset.sum_le_sum (g:=fun k => (Sample.raw n k - f t)^2 *
    Sample.prob K n x k) fun k hk => ?_).trans ?_
  · apply mul_le_mul_of_nonneg_right _ (Sample.prob_nonneg ha hc _ _ k)
    have hgap : δ ≤ |Sample.raw n k - f t| := by
      by_contra! hbad
      obtain ⟨h₁,h₂⟩ := hmod t ht _ hbad
      exact (Finset.mem_filter.mp hk).2.elim (fun h => h₁.not_ge h) (fun h => h₂.not_ge h)
    simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hgap 2
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
      mul_nonneg (sq_nonneg _) (Sample.prob_nonneg ha hc _ _ k)

variable {A : ℝ → End} {Y : ℝ → ℝ → ↥neutral}

/-- One fixed resolution is enough for any prescribed tolerance and error
probability once h is small enough. The same bound holds at all finer resolutions. -/
theorem reliable (hT : 0 ≤ T) (hf : ContinuousOn f (Icc (-T) T))
    (hi : InjOn f (Icc (-T) T))
    (ha : ∀ h > 0, IsSelfAdjoint (A h)) (hc : ∀ h > 0, ‖A h‖ ≤ 1)
    (hy : ∀ h > 0, ∀ t, |t| ≤ T → ‖Y h t‖ = 1)
    (hr : UniformZero (𝓝[>] 0) T (fun h t => ‖A h (Y h t) - (f t:ℂ) • Y h t‖))
    (hg : ContinuousOn g (Icc (-T) T)) (hη : 0 < η) (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n : ℕ, m ≤ n → ∀ t : ℝ, |t| ≤ T →
      |failure T f g (A h) n (Y h t) t η| < ε := by
  obtain ⟨δ,hδ,h⟩ := failure_bound hT hf hi hg hη
  have hp := sq_pos_of_pos hδ
  have hk := half_pos (mul_pos hp he)
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℕ)).and
    (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hk)))
  refine ⟨m,(hm m le_rfl).1,?_⟩
  filter_upwards [self_mem_nhdsWithin,hr _ (Real.sqrt_pos.mpr hk)] with v hv hs n hn t ht
  obtain ⟨hn₀,hn₁⟩ := hm n hn
  have hx := hy v hv t ht
  rw [abs_of_nonneg (failure_range (ha v hv) (hc v hv) hx T f g n t η).1]
  have hs' := pow_lt_pow_left₀ (abs_lt.mp (hs t ht)).2 (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt hk.le] at hs'
  apply (mul_lt_mul_iff_right₀ hp).mp
  exact (h (ha v hv) (hc v hv) hn₀ hx ht).trans_lt
    ((add_lt_add hs' hn₁).trans_eq (add_halves _))

/-- No relation between the resolution growth rate and the residual decay
rate is needed. The pointer may have either orientation. -/
theorem consistency (hT : 0 ≤ T) (hf : ContinuousOn f (Icc (-T) T))
    (hi : InjOn f (Icc (-T) T))
    (ha : ∀ h > 0, IsSelfAdjoint (A h)) (hc : ∀ h > 0, ‖A h‖ ≤ 1)
    (hy : ∀ h > 0, ∀ t, |t| ≤ T → ‖Y h t‖ = 1)
    (hr : UniformZero (𝓝[>] 0) T (fun h t => ‖A h (Y h t) - (f t:ℂ) • Y h t‖))
    {N : ℝ → ℕ} (hN : Tendsto N (𝓝[>] (0:ℝ)) atTop)
    (hg : ContinuousOn g (Icc (-T) T)) (hη : 0 < η) :
    UniformZero (𝓝[>] 0) T (fun h t => failure T f g (A h) (N h) (Y h t) t η) := by
  intro ε he
  obtain ⟨m,_,hb⟩ := reliable hT hf hi ha hc hy hr hg hη he
  filter_upwards [hb,hN.eventually (eventually_ge_atTop m)] with h hh hm
  exact hh (N h) hm

/-- A single finite physical POVM per h and one calibration table serve all
continuous postprocessings. Convergence is uniform in time for each readout. -/
theorem measure (hT : 0 ≤ T) (hf : ContinuousOn f (Icc (-T) T))
    (hm : StrictMonoOn f (Icc (-T) T))
    (ha : ∀ h > 0, IsSelfAdjoint (A h)) (hc : ∀ h > 0, ‖A h‖ ≤ 1)
    (hy : ∀ h > 0, ∀ t, |t| ≤ T → ‖Y h t‖ = 1)
    (hr : UniformZero (𝓝[>] 0) T (fun h t => ‖A h (Y h t) - (f t:ℂ) • Y h t‖)) :
    (∀ h > 0, Sample.IsPOVM (Sample.measurement (A h) (Sample.resolution h))) ∧
    ∀ g : ℝ → ℝ, ContinuousOn g (Icc (-T) T) → ∀ η : ℝ, 0 < η →
      UniformZero (𝓝[>] 0) T (fun h t =>
        failure T f g (A h) (Sample.resolution h) (Y h t) t η) :=
  ⟨fun h hh => Sample.povm (ha h hh) (hc h hh) _,
    fun _ hg _ hη => consistency hT hf hm.injOn ha hc hy hr Sample.resolution_limit hg hη⟩

#print axioms reliable
#print axioms consistency
#print axioms measure
#print axioms decode_radius
#print axioms report_inside
#print axioms born
#print axioms failure_range
#print axioms failure_bound
end ADM.Quantum.Motion.Moving.OneShot

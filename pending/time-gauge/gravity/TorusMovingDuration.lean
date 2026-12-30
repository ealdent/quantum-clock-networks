import TorusHelixExpansion
import TorusHomogeneousSpacetime

/-! # Signed proper-time calibration for the helical Einstein clock

The state is spatially varying, but the lapse is constant on each slice and
the normalized shift vanishes. The calibration applies at every point. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge)
open TorusAtlas.Helix (Clock Params lift scalar_iff lapse_square lapse_smaller)
open TorusAtlas.Homogeneous (proper line axisTime normal_pair path_regular lapse_range)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

variable {s c ε p t t' : ℝ} {u : Atlas s c} {Y : ℝ → Params}

/-- A signed integral, oriented along increasing log scale. -/
def duration (b : Gauge u) (Y : ℝ → Params) : ℝ → ℝ := proper b (lift ∘ Y)

theorem duration_zero (b : Gauge u) (Y : ℝ → Params) : duration b Y 0 = 0 := by
  simp [duration,proper]

variable (h : Clock u p ε Y) (b : Gauge u)
include h

private theorem duration_between (ht : t ∈ Ioo (-ε) ε) :
    uIcc (0:ℝ) t ⊆ Ioo (-ε) ε := by
  intro r hr
  exact ⟨(lt_min h.start.1 ht.1).trans_le hr.1,hr.2.trans_lt (max_lt h.start.2 ht.2)⟩

/-- The same elapsed time is obtained at any fixed spatial point using
any witness of the normalized gauge for the atlas. -/
theorem duration_integral (b' : Gauge u) (x : Point) (ht : t ∈ Ioo (-ε) ε) :
    duration b Y t = ∫ r in (0:ℝ)..t, |eval x (b'.N (lift (Y r)))| := by
  apply intervalIntegral.integral_congr
  intro r hr
  have he := h.prepared r (duration_between h ht hr)
  dsimp only [Function.comp_apply]
  rw [(b.independent b' he.ball).1,scalar_iff.mp (he.lapse_shift b).1 x]

theorem duration_eq (b' : Gauge u) (ht : t ∈ Ioo (-ε) ε) :
    duration b Y t = duration b' Y t := duration_integral h b b' 0 ht

theorem duration_rate (ht : t ∈ Ioo (-ε) ε) :
    HasDerivAt (duration b Y) |eval 0 (b.N (lift (Y t)))| t := by
  have hc : ContinuousOn (fun r => |eval 0 (b.N (lift (Y r)))|) (Ioo (-ε) ε) := by
    intro r hr
    have hg := h.regular.contDiffAt (isOpen_Ioo.mem_nhds hr)
    have hl := (path_regular b (γ := lift ∘ Y) (h.prepared r hr).ball hg).lapse 0
    have hh : ContinuousAt (fun r => eval 0 (b.N (lift (Y r)))) r :=
      hl.continuousAt.comp (f := fun x : ℝ => (x,(0:Point)))
        (continuousAt_id.prodMk_nhds continuousAt_const)
    exact hh.abs.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono (duration_between h ht)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))

theorem duration_continuous : ContinuousOn (duration b Y) (Ioo (-ε) ε) :=
  fun _ ht => (duration_rate h b ht).continuousAt.continuousWithinAt

/-- The coordinate tangent is normal on the actual helical trajectory. -/
theorem duration_line (x : Point) (ht : t ∈ Ioo (-ε) ε) :
    line b (lift (Y t)) x (1,0) (1,0) = -(deriv (duration b Y) t)^2 := by
  have hg := (h.prepared t ht).lapse_shift b
  have hz : (fun i => eval x (b.shift (lift (Y t)) i)) = (0:Point) := by
    funext i
    rw [hg.2,Pi.zero_apply,map_zero,Pi.zero_apply]
  have he : axisTime b (lift (Y t)) x = (1,0) := by rw [axisTime,hz,neg_zero]
  rw [← he,normal_pair,axisTime,mul_one,(duration_rate h b ht).deriv,sq_abs,scalar_iff.mp hg.1 x]

theorem duration_deriv (x : Point) (ht : t ∈ Ioo (-ε) ε) :
    HasDerivAt (duration b Y) (Real.sqrt (-line b (lift (Y t)) x (1,0) (1,0))) t := by
  have hd := duration_rate h b ht
  rw [duration_line h b x ht,neg_neg,hd.deriv,Real.sqrt_sq (abs_nonneg _)]
  exact hd

theorem duration_bounds (ht : t ∈ Ioo (-ε) ε) (ht' : t' ∈ Ioo (-ε) ε) (hle : t ≤ t') :
    476/125 * (t'-t) ≤ |c| * (duration b Y t' - duration b Y t) ∧
      |c| * (duration b Y t' - duration b Y t) ≤ 524/125 * (t'-t) := by
  let f : ℝ → ℝ := fun r => |c| * duration b Y r
  have hd (r : ℝ) (hr : r ∈ Ioo (-ε) ε) : HasDerivAt f (|c| * |eval 0 (b.N (lift (Y r)))|) r :=
    (duration_rate h b hr).const_mul _
  have hc : ContinuousOn f (Ioo (-ε) ε) := continuousOn_const.mul (duration_continuous h b)
  have hf : DifferentiableOn ℝ f (interior (Ioo (-ε) ε)) :=
    fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt
  rw [mul_sub |c|]
  constructor
  · refine (convex_Ioo _ _).mul_sub_le_image_sub_of_le_deriv hc hf ?_ t ht t' ht' hle
    intro r hr
    rw [(hd _ (interior_subset hr)).deriv]
    exact (lapse_range b _ _).1
  · refine (convex_Ioo _ _).image_sub_le_mul_sub_of_deriv_le hc hf ?_ t ht t' ht' hle
    intro r hr
    rw [(hd _ (interior_subset hr)).deriv]
    exact (lapse_range b _ _).2

theorem duration_strict : StrictMonoOn (duration b Y) (Ioo (-ε) ε) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hp := (mul_pos (by norm_num : 0 < (476:ℝ)/125) (sub_pos.mpr hlt)).trans_le
    (duration_bounds h b ht₁ ht₂ hlt.le).1
  exact sub_pos.mp (pos_of_mul_pos_right hp (abs_nonneg c))

theorem duration_calibration (b' : Gauge u) (ht : t ∈ Ioo (-ε) ε) (ht' : t' ∈ Ioo (-ε) ε) :
    |c| * |duration b' Y t' - duration b Y t| ≤ 524/125 * |t'-t| := by
  rw [duration_eq h b' b ht']
  rcases le_total t t' with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr ((duration_strict h b).monotoneOn ht ht' he)),
      abs_of_nonneg (sub_nonneg.mpr he)]
    exact (duration_bounds h b ht ht' he).2
  · rw [abs_sub_comm,abs_sub_comm t',
      abs_of_nonneg (sub_nonneg.mpr ((duration_strict h b).monotoneOn ht' ht he)),
      abs_of_nonneg (sub_nonneg.mpr he)]
    exact (duration_bounds h b ht' ht he).2

#print axioms duration_zero
#print axioms duration_eq
#print axioms duration_deriv
#print axioms duration_continuous
#print axioms duration_strict
#print axioms duration_calibration

/-- The proper time per unit of log scale is already different at launch
from the zero-momentum de Sitter value. -/
theorem duration_launch :
    deriv (duration b Y) 0 = 4 / Real.sqrt (c^2 + (16/3)*Real.exp (-(6*s))*p^2) ∧
    deriv (duration b Y) 0 < 4 / |c| := by
  have h₀ := h.prepared 0 h.start
  rw [h.initial] at h₀
  rw [(duration_rate h b h.start).deriv,h.initial]
  have hd : 0 < c^2 + (16/3)*Real.exp (-(6*s))*p^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero u.branch) (by positivity)
  constructor
  · apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,div_pow,Real.sq_sqrt hd.le,eq_div_iff hd.ne',mul_comm]
    exact (lapse_square h₀ b 0).trans (by norm_num)
  · apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,div_pow,sq_abs]
    exact (lapse_smaller h₀ h.kick_ne b 0).trans_eq (by norm_num)

#print axioms duration_launch

/-- A globally continuous reporting function exists even when the chart
trajectory itself is supplied only on an open interval. Only the values in
that interval receive a geometrical interpretation. -/
theorem duration_global :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ EqOn τ (duration b Y) (Ioo (-ε) ε) ∧ τ 0 = 0 ∧
      StrictMonoOn τ (Ioo (-ε) ε) ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ x : Point,
        HasDerivAt τ (Real.sqrt (-line b (lift (Y t)) x (1,0) (1,0))) t := by
  have hc := abs_pos.mpr u.branch
  let C : NNReal := ⟨(524/125) / |c|, by positivity⟩
  have hl : LipschitzOnWith C (duration b Y) (Ioo (-ε) ε) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr v hv
    rw [Real.dist_eq,Real.dist_eq]
    change _ ≤ ((524/125) / |c|) * |r-v|
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ |c|]
    exact duration_calibration h b b hv hr
  obtain ⟨τ,hτ,he⟩ := hl.extend_real
  refine ⟨τ,hτ.continuous,he.symm,(he h.start).symm.trans (duration_zero b Y),?_,?_⟩
  · intro r hr v hv hrv
    rw [← he hr,← he hv]
    exact duration_strict h b hr hv hrv
  intro r hr x
  apply (duration_deriv h b x hr).congr_of_eventuallyEq
  exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun _ hy => (he hy).symm

#print axioms duration_global

end ADM.Quantum.Motion.Moving

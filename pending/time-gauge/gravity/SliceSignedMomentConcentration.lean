import SliceSignedMomentBase

/-! # Concentration of normalized powers on the supported top level -/
noncomputable section
namespace ADM.Slice.Signed
open Filter Set Endpoint
open scoped Topology
set_option maxHeartbeats 700000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  {m : Mean Ω} {a w : C(Ω,ℝ)}

namespace Peak
variable (p : Peak m a)
include p

/-- Each rate below the endpoint has a fixed positive comparison mass.
The endpoint need not be an atom. -/
theorem M_lower {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * r^n ≤ M m a n := by
  let u : C(Ω,ℝ) := ⟨fun ξ => max (a ξ-r) 0, (a.continuous.sub continuous_const).max
    continuous_const⟩
  obtain ⟨ξ,hξ,he⟩ := p.attained
  have hu : 0 < m.avg u := m.strict (fun _ => le_max_right _ _) hξ
    ((show 0 < a ξ-r by rw [he]; linarith).trans_le (le_max_left _ _))
  refine ⟨m.avg u,hu,fun n => ?_⟩
  have ht : m.avg ((r^n) • u) ≤ m.avg (a^n) := by
    apply m.mono
    intro η
    rw [ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul]
    change r^n * max (a η-r) 0 ≤ _
    rcases le_total (a η) r with h | h
    · rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
      exact (pow_pos (p.pos η) _).le
    rw [max_eq_left (sub_nonneg.mpr h)]
    exact (mul_le_of_le_one_right (pow_nonneg hr n)
      (show a η-r ≤ 1 by linarith [p.le η])).trans (pow_le_pow_left₀ hr h n)
  rw [map_smul,smul_eq_mul,mul_comm] at ht
  exact ht

theorem exponential_small {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    Tendsto (fun n : ℕ => r^n / M m a n) atTop (𝓝 0) := by
  obtain ⟨s,hs,h₁⟩ := exists_between h1
  have hsp := hr.trans_lt hs
  obtain ⟨c,hc,he⟩ := p.M_lower hsp.le h₁
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr hsp.le)
    ((div_lt_one hsp).mpr hs)
  have ht : Tendsto (fun n : ℕ => (r/s)^n / c) atTop (𝓝 0) := by
    simpa using hq.div_const c
  refine squeeze_zero (fun n => div_nonneg (pow_nonneg hr _) (p.M_pos n).le) (fun n => ?_) ht
  rw [div_pow,show r^n / s^n / c = r^n / (s^n*c) by ring]
  exact div_le_div_of_nonneg_left (pow_nonneg hr n) (by positivity)
    ((mul_comm _ _).trans_le (he n))

theorem away {ε : ℝ} (hε : 0 < ε) (hw : ∀ ξ ∈ m.support, a ξ = 1 → w ξ = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ ξ ∈ m.support, ε ≤ |w ξ| → a ξ ≤ r := by
  let S := m.support ∩ {ξ | ε ≤ |w ξ|}
  have hc : IsCompact S := m.compact.inter_right (isClosed_le continuous_const w.continuous.abs)
  by_cases hn : S.Nonempty
  · obtain ⟨ξ,hξ,he⟩ := hc.exists_isMaxOn hn a.continuous.continuousOn
    refine ⟨a ξ,(p.pos ξ).le,lt_of_le_of_ne (p.le ξ) ?_,fun η hη h => he ⟨hη,h⟩⟩
    intro h
    have ha : ε ≤ |w ξ| := hξ.2
    rw [hw ξ hξ.1 h,abs_zero] at ha
    exact hε.not_ge ha
  exact ⟨0,le_rfl,zero_lt_one,fun η hη h => (hn ⟨η,hη,h⟩).elim⟩

/-- A function small near the supported maximizing set has a uniformly
small normalized average, up to the tail below a strict sublevel. -/
theorem Y_control {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hw : ∀ ξ ∈ m.support, ε ≤ |w ξ| → a ξ ≤ r) (n : ℕ) :
    |Y m a w n| ≤ ε * M m a n + ‖w‖ * r^n := by
  let f : C(Ω,ℝ) := ε • a^n + ContinuousMap.const Ω (‖w‖ * r^n)
  have ht (ξ : Ω) (hξ : ξ ∈ m.support) : |(w*a^n) ξ| ≤ f ξ := by
    simp only [f,ContinuousMap.add_apply,ContinuousMap.const_apply,ContinuousMap.smul_apply,
      ContinuousMap.mul_apply,ContinuousMap.pow_apply,smul_eq_mul,abs_mul,
      abs_of_pos (pow_pos (p.pos ξ) n)]
    rcases le_total |w ξ| ε with h | h
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right h (pow_pos (p.pos ξ) _).le) (by positivity)
    · exact le_add_of_nonneg_of_le (mul_nonneg hε (pow_pos (p.pos ξ) _).le)
        (mul_le_mul (w.norm_coe_le_norm ξ) (pow_le_pow_left₀ (p.pos ξ).le (hw ξ hξ h) n)
          (pow_pos (p.pos ξ) _).le (norm_nonneg _))
  have he : |m.avg (w*a^n)| ≤ m.avg f := by
    rw [abs_le,neg_le]
    exact ⟨by rw [← map_neg]; exact m.mono_support fun ξ hξ => (neg_le_abs _).trans (ht ξ hξ),
      m.mono_support fun ξ hξ => (le_abs_self _).trans (ht ξ hξ)⟩
  simpa only [Y,M,f,map_add,map_smul,smul_eq_mul,m.const] using he

theorem concentration (hw : ∀ ξ ∈ m.support, a ξ = 1 → w ξ = 0) :
    Tendsto (fun n => m.avg (w*a^n) / M m a n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,h₁,he⟩ := p.away (half_pos hε) hw
  have hc : Tendsto (fun n : ℕ => ‖w‖ * (r^n / M m a n)) atTop (𝓝 0) := by
    simpa using (p.exponential_small hr h₁).const_mul ‖w‖
  filter_upwards [hc.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (p.M_pos n)]
  change |Y m a w n| / M m a n < _
  rw [← mul_div_assoc,div_lt_iff₀ (p.M_pos n)] at hn
  rw [div_lt_iff₀ (p.M_pos n)]
  linarith only [p.Y_control (half_pos hε).le hr he n,hn]

end Peak
#print axioms Peak.M_lower
#print axioms Peak.exponential_small
#print axioms Peak.concentration
end ADM.Slice.Signed

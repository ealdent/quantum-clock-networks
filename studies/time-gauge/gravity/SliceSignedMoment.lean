import SliceSignedMomentRatio

/-! # Stability of the linearly weighted endpoint asymptotic -/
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

theorem j_bounds (hw : ∀ ξ ∈ m.support, 0 < w ξ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (((n:ℝ)+1)*M m a n) ≤ j m a w n ∧
      j m a w n ≤ ‖w‖ * (((n:ℝ)+1)*M m a n) := by
  obtain ⟨c,hc,he⟩ := p.bounds hw
  refine ⟨c,hc,fun n => ?_⟩
  have hn : 0 ≤ (n:ℝ)+1 := by positivity
  unfold j
  rw [mul_left_comm c, mul_left_comm ‖w‖]
  exact ⟨mul_le_mul_of_nonneg_left (he n).1 hn,mul_le_mul_of_nonneg_left (he n).2 hn⟩

variable {b : ℕ → ℝ} {C : ℝ}

theorem relative_error (hw : ∀ ξ ∈ m.support, 0 < w ξ)
    (hb : ∀ᶠ n in atTop, |b n - j m a w n| ≤ C*M m a n) :
    Tendsto (fun n => b n / j m a w n) atTop (𝓝 1) := by
  obtain ⟨c,hc,he⟩ := p.j_bounds hw
  have ht : Tendsto (fun n : ℕ => (|C|/c) * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (|C|/c)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hb,ht.eventually (gt_mem_nhds hε)] with n hn hr
  have hp := p.j_pos hw n
  have hM := p.M_pos n
  rw [Real.dist_eq,← div_self hp.ne',← sub_div,abs_div,abs_of_pos hp]
  refine lt_of_le_of_lt ?_ hr
  calc
    _ ≤ |C| * M m a n / (c*(((n:ℝ)+1)*M m a n)) :=
      (div_le_div_of_nonneg_right (hn.trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) hM.le)) hp.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (he n).1)
    _ = _ := by field_simp

theorem perturbed_pos (hw : ∀ ξ ∈ m.support, 0 < w ξ)
    (hb : ∀ᶠ n in atTop, |b n - j m a w n| ≤ C*M m a n) :
    ∀ᶠ n in atTop, 0 < b n := by
  filter_upwards [(p.relative_error hw hb).eventually (lt_mem_nhds zero_lt_one)] with n hn
  exact (div_pos_iff_of_pos_right (p.j_pos hw n)).mp hn

theorem perturbed_bounds (hw : ∀ ξ ∈ m.support, 0 < w ξ)
    (hb : ∀ᶠ n in atTop, |b n - j m a w n| ≤ C*M m a n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (((n:ℝ)+1)*M m a n) ≤ b n ∧
      b n ≤ (2*‖w‖) * (((n:ℝ)+1)*M m a n) := by
  obtain ⟨c,hc,he⟩ := p.j_bounds hw
  have ht := p.relative_error hw hb
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    ht.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with n hl hu
  rw [lt_div_iff₀ (p.j_pos hw n)] at hl
  rw [div_lt_iff₀ (p.j_pos hw n)] at hu
  constructor <;> linarith only [hl,hu,(he n).1,(he n).2]

/-- Additive errors of the size of the unweighted moments are harmless
even when they oscillate or have unrelated signs for different indices. -/
theorem perturbed_ratio (hw : ∀ ξ ∈ m.support, 0 < w ξ)
    (hb : ∀ᶠ n in atTop, |b n - j m a w n| ≤ C*M m a n) (k : ℕ) :
    Tendsto (fun n => b (n-k) / b n) atTop (𝓝 1) := by
  have ht := p.relative_error hw hb
  have hshift : Tendsto (fun n : ℕ => n-k) atTop atTop := by
    apply tendsto_atTop.2
    intro l
    filter_upwards [eventually_ge_atTop (l+k)] with n hn
    omega
  have hg : Tendsto (fun n => (b (n-k) / j m a w (n-k)) *
      (j m a w (n-k) / j m a w n) / (b n / j m a w n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,one_mul,div_one] using
      (((ht.comp hshift).mul (p.j_ratio hw k)).div ht one_ne_zero)
  apply hg.congr'
  filter_upwards [p.perturbed_pos hw hb] with n hn
  have hi := p.j_pos hw n
  have hk := p.j_pos hw (n-k)
  field_simp

end Peak
#print axioms Peak.j_bounds
#print axioms Peak.relative_error
#print axioms Peak.perturbed_pos
#print axioms Peak.perturbed_bounds
#print axioms Peak.perturbed_ratio
end ADM.Slice.Signed

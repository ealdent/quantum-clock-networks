import SliceSignedOperatorBase
import SliceSignedMoment
import SliceSignedTauber

/-! # Absolute convergence of a characteristic root on the closed unit interval -/
noncomputable section
namespace ADM.Slice.Signed
open Filter Set Finset
open Endpoint (q halfSq Mean)
open scoped Topology
set_option maxHeartbeats 1000000

namespace Band

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] (p : Band Ω) (m : Mean Ω)

def F (n : ℕ) : ℝ := m.avg (p.r * p.unit.D n)
def G (n : ℕ) : ℝ := m.avg (p.r * p.unit.G n)

omit [CompactSpace Ω] in
theorem D_apply (n : ℕ) (ξ : Ω) :
    p.unit.D n ξ = Endpoint.d (p.a ξ) (p.b ξ) n := by
  change 1 * Endpoint.d (p.a ξ) (p.b ξ) n = _
  rw [one_mul]

omit [CompactSpace Ω] in
theorem G_apply (n : ℕ) (ξ : Ω) :
    p.unit.G n ξ = Endpoint.g (p.a ξ) (p.b ξ) n := by
  change 1 * Endpoint.g (p.a ξ) (p.b ξ) n = _
  rw [one_mul]

end Band

namespace Coeff
open Endpoint
variable {a b t : ℝ}

/-- The finite loss bounds control the absolute series at the endpoint. -/
theorem d_summable (hb : 0 < b) (ha : b < a) (ha' : a ≤ 1) :
    Summable (d a b) := by
  have hs : Summable (lossCoeff a b) := by
    apply summable_of_sum_range_le (loss_nn hb ha) (c:=1-Real.sqrt (q a b 1))
    intro N
    simpa only [one_pow,mul_one] using
      root_edge hb ha one_pos (show 1*a ≤ 1 by rwa [one_mul]) N
  exact ((hasSum_ite_eq (0:ℕ) (1:ℝ)).summable.sub hs).congr
    (fun n => by simp only [lossCoeff,sub_sub_cancel])

private theorem power_bound (u : ℝ) (ht : |t| ≤ 1) (n : ℕ) : ‖u*t^n‖ ≤ |u| := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)

/-- Radial continuity gives equality even at a zero of the root. -/
theorem d_boundary (hb : 0 < b) (ha : b < a) (ha' : a ≤ 1) (ht : |t| ≤ 1) :
    HasSum (fun n => d a b n * t^n) (Real.sqrt (q a b t)) := by
  have hs := (d_summable hb ha ha').abs
  have hx : Summable (fun n => d a b n * t^n) :=
    hs.of_norm_bounded (fun n => power_bound _ ht n)
  have hc : ContinuousOn (fun u : ℝ => ∑' n, d a b n * (u*t)^n) (Icc 0 1) := by
    apply continuousOn_tsum (fun _ => by fun_prop) hs
    intro n u hu
    apply power_bound
    rw [abs_mul,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right hu.1 ht).trans hu.2
  have hi : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with u hu hu'
    exact ⟨le_of_lt hu',le_of_lt hu⟩
  have h₁ := (hc 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp hi
  have hr : Continuous (fun x : ℝ => Real.sqrt (q a b (x*t))) := by unfold q; fun_prop
  have h₂ := (hr.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Iio 1))
  have he : (fun u : ℝ => Real.sqrt (q a b (u*t))) =ᶠ[𝓝[<] 1]
      (fun u : ℝ => ∑' n, d a b n * (u*t)^n) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with u hu hu'
    have hsmall : |u*t| * a < 1 := by
      rw [abs_mul,abs_of_pos hu']
      refine (mul_le_of_le_one_right (mul_nonneg hu'.le (abs_nonneg _)) ha').trans_lt ?_
      exact (mul_le_of_le_one_right hu'.le ht).trans_lt hu
    exact (d_sum hb ha hsmall).tsum_eq.symm
  have h := tendsto_nhds_unique h₁ (h₂.congr' he)
  rw [one_mul] at h
  exact h ▸ hx.hasSum

#print axioms d_summable
#print axioms d_boundary

end Coeff
end ADM.Slice.Signed

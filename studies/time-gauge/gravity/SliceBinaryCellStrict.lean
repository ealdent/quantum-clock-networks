import SliceBinaryCellLocal
import SliceNoiseState

/-! # Strict intrinsic noise on every state for gates with two open patches -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace BinaryCell
open MeasureTheory Pair Shift Hardy
variable {K : Set ℝ} {P : Op H} (g : Gate K P)

theorem no_open_zero (x : Space) (hi : (interior K).Nonempty)
    (hz : ∀ᵐ r ∂volume, r ∈ K → embed x r = 0) : x = 0 := by
  obtain ⟨m,hm⟩ := hi
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hm)
  apply noHole x (m:=m) hd
  filter_upwards [hz] with r hr he
  exact hr (hsub (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact he)))

include g

theorem Gate.leaks (hi : (interior K).Nonempty) (ho : (interior Kᶜ).Nonempty)
    {x : Space} (hx : x ≠ 0) : leak embed P x ≠ 0 := by
  intro h
  change P (embed x) - embed (compress embed P x) = 0 at h
  have he := sub_eq_zero.mp h
  have h₁ : compress embed P x = 0 := by
    apply no_open_zero _ ho
    rw [← he]
    filter_upwards [g.acts (embed x)] with r hr hk
    rw [hr,indicator_of_notMem hk]
  rw [h₁,map_zero] at he
  apply hx
  apply no_open_zero _ hi
  have h₂ := g.acts (embed x)
  rw [he] at h₂
  filter_upwards [h₂,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r hr hzero hk
  rw [hzero,indicator_of_mem hk] at hr
  exact hr.symm

theorem Gate.strict (hi : (interior K).Nonempty) (ho : (interior Kᶜ).Nonempty)
    {x : Space} (hx : x ≠ 0) :
    let Q := compress embed P
    0 < (⟪x,(Q-Q*Q) x⟫_ℂ).re := by
  have hs := intrinsic_state embed g.self x
  rw [intrinsic,pow_two,pow_two,g.idem] at hs
  dsimp only
  rw [hs]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (g.leaks hi ho hx))

theorem Gate.injective_noise (hi : (interior K).Nonempty) (ho : (interior Kᶜ).Nonempty)
    {x : Space} (hx : x ≠ 0) :
    let Q := compress embed P
    (Q-Q*Q) x ≠ 0 := by
  dsimp only
  intro h
  have hh := g.strict hi ho hx
  dsimp only at hh
  change (compress embed P - compress embed P * compress embed P) x = 0 at h
  rw [h,inner_zero_right,Complex.zero_re] at hh
  exact lt_irrefl _ hh
#print axioms no_open_zero
#print axioms Gate.leaks
#print axioms Gate.strict
#print axioms Gate.injective_noise

end BinaryCell

end ADM.Slice

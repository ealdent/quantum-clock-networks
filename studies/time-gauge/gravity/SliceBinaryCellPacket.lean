import SliceBinaryCellStrict
import SliceHardyBoostPacket
import SliceHardyBoostApprox

/-! # Strict noise, arbitrarily small on normalized modulated packets -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace BinaryCell
open MeasureTheory Pair Shift Hardy
variable {A : Op Space} {K : Set ℝ} {P : Op H}

theorem zero_packets (ha : Approx A 0) {x : H} (hx : ‖x‖ = 1) :
    Tendsto (fun n => A (packet n x)) atTop (𝓝 0) := by
  have hn := lift_norm x
  rw [hx] at hn
  have h₀ := hn.eventually_ne (one_ne_zero)
  have hi : Tendsto (fun n => (‖lift n x‖ : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa using (hn.ofReal.inv₀ (by simp))
  have ht : Tendsto (fun n => A (lift n x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa using ha.norm_tendsto x
  have h := hi.smul ht
  rw [smul_zero] at h
  apply h.congr'
  filter_upwards [h₀] with n hn'
  simp only [packet,if_neg hn',map_smul]

theorem Gate.zero_approx (g : Gate K P) :
    Approx (compress embed P - compress embed P * compress embed P) 0 := by
  have h := approx_compress g.symbol
  simpa only [g.idem,sub_self] using h.sub (h.mul h)

theorem Gate.small (g : Gate K P) {x : H} (hx : ‖x‖ = 1) :
    let Q := compress embed P
    Tendsto (fun n => (Q-Q*Q) (packet n x)) atTop (𝓝 0) :=
  zero_packets g.zero_approx hx

theorem half_interior :
    (interior {r | tag r = false}).Nonempty ∧ (interior {r | tag r = false}ᶜ).Nonempty := by
  have h : {r | tag r = false} = Ioi (0:ℝ) := by ext r; simp [tag]
  rw [h,isOpen_Ioi.interior_eq,compl_Ioi,interior_Iic]
  exact ⟨nonempty_Ioi,nonempty_Iio⟩
#print axioms zero_packets
#print axioms Gate.zero_approx
#print axioms Gate.small
#print axioms half_interior

end BinaryCell

end ADM.Slice

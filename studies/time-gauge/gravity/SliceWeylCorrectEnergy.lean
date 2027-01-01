import SliceWeylCorrectBase
import SliceWeylLift

/-! # All-order recoil cancellation on a prescribed charge alphabet. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Reserve
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
open WaveSharp (Momentum)

def adjusted (m : ℕ) (s : Finset Momentum) : Lift.Scheme where
  occupation := correct m s
  extra _ := 6 + padCount m s
  fee R := 6 * (R:ℝ) + basePad m R s

theorem inactive (m R : ℕ) {s : Finset Momentum} {P : Momentum} (hP : P ∉ s) :
    total (pad m R s P) = basePad m R s := by
  unfold pad basePad Pad.blocks
  apply congrArg total
  refine Finset.sum_congr rfl fun D hD => ?_
  have hn : D ≠ P := by rintro rfl; exact hP hD
  simp [Pad.copies,Pad.entry,hn]

theorem correct_total (m R : ℕ) (s : Finset Momentum) (μ : Occ) (hr : size μ < R) :
    total (correct m s R μ) = total μ + 6 * (R:ℝ) + bill R (charge μ)
      + total (pad m R s (charge μ)) := by
  have add (μ ν : Occ) : total (μ+ν) = total μ + total ν := by
    simp [total,Multiset.map_add]
  rw [correct,add,encode_total,level_of_lt hr]

theorem corrected_recoil (m R : ℕ) {s : Finset Momentum} {μ : Occ}
    (hs : charge μ ∈ s) (hr : size μ < R) :
    Lift.relative (adjusted m s) R μ - total μ =
      ∑ j : Fin 3, remnant m R (charge μ j : ℝ) := by
  change total (correct m s R μ) - (6 * (R:ℝ) + basePad m R s) - total μ = _
  rw [correct_total _ _ _ _ hr,pad_total _ _ hs]
  simp only [bill,padCorrection,remnant,tilt,Finset.sum_sub_distrib]
  ring

theorem order_limit (m : ℕ) {s : Finset Momentum} {μ : Occ} (hs : charge μ ∈ s) :
    Tendsto (fun R : ℕ => (R:ℝ)^m * (Lift.relative (adjusted m s) R μ - total μ))
      atTop (𝓝 0) := by
  have h := tendsto_finset_sum (Finset.univ : Finset (Fin 3))
    (fun j _ => remnant_limit m (charge μ j : ℝ))
  rw [Finset.sum_const_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (size μ)] with R hr
  rw [corrected_recoil m R hs hr,Finset.mul_sum]

theorem less_order {m n : ℕ} {f : ℕ → ℝ} (hn : n ≤ m)
    (hf : Tendsto (fun R : ℕ => (R:ℝ)^m * f R) atTop (𝓝 0)) :
    Tendsto (fun R : ℕ => (R:ℝ)^n * f R) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_zero_iff_norm_tendsto_zero.mp hf)
  filter_upwards [eventually_ge_atTop 1] with R hr
  simp only [norm_mul,norm_pow,Real.norm_natCast]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by exact_mod_cast hr : 1 ≤ (R:ℝ)) hn) (norm_nonneg _)

theorem scheme (m : ℕ) (s : Finset Momentum) : Lift.Reserve (adjusted m s) where
  inj := correct_injective m s
  zero := correct_zero m s
  charge := correct_charge m s
  count := correct_card m s
  limit μ := by
    by_cases h : charge μ ∈ s
    · have h' := less_order (Nat.zero_le m) (order_limit m h)
      simpa only [pow_zero,one_mul,sub_add_cancel,zero_add] using h'.add_const (total μ)
    · have h' := (cost_limit μ).add_const (total μ)
      rw [zero_add] at h'
      apply h'.congr'
      filter_upwards [eventually_gt_atTop (size μ)] with R hr
      change _ = total (correct m s R μ) - (6*(R:ℝ) + basePad m R s)
      rw [correct_total _ _ _ _ hr,inactive _ _ h,encode_total,level_of_lt hr]
      ring

#print axioms inactive
#print axioms correct_total
#print axioms corrected_recoil
#print axioms order_limit
#print axioms less_order
#print axioms scheme

end Tidal.Fock.Reserve

end ADM.Slice

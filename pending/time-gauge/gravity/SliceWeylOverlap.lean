import SliceWeylKernel

/-! # From the positive-frequency two-point function to the causal commutator. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega sincTime)
open Projector
open Smear (Profile)
open LocalAction.Torus (chord)
open scoped InnerProduct Real
variable {δ t : ℝ} {x y : X} {p : Profile δ} {k : Momentum} {F : Momentum → ℂ}
set_option maxHeartbeats 1400000
open Quantum.LatticeTT (turn pol)
open scoped ComplexConjugate
set_option maxRecDepth 3000
open Slot
open WaveSharp (angle_sub angle_neg angle_add)
variable {ε r : ℝ} {q : Profile ε} {u v : Slot}

variable {η : ℝ} {w : Profile η}

/-- In the two-point function the spatial *amplitudes* multiply. -/
theorem beam_eval (hw : ∀ k, area w k = area p k * area q k)
    (u v : Slot) (r t : ℝ) (x y : X) (k : Momentum) :
    ∑' d, conj (packet p u r x (k,d)) * packet q v t y (k,d) =
      beam w u v (t-r) (x-y) k := by
  rw [beam,pair,Complex.ofReal_sum,Finset.sum_mul,tsum_fintype]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [packet,map_mul,Complex.conj_ofReal,← phase_neg,← signal_mul w hw,
    angle_sub,Complex.ofReal_mul]
  rw [show omega k * (t-r) + (angle k x-angle k y) =
      -(omega k * r - angle k x) + (omega k * t - angle k y) by ring,phase_add]
  ring

theorem beam_hasSum (hw : ∀ k, area w k = area p k * area q k)
    (u v : Slot) (r t : ℝ) (x y : X) :
    HasSum (beam w u v (t-r) (x-y))
      (∑' m, conj (packet p u r x m) * packet q v t y m) := by
  have h := Fock.overlap_sum (packet_sum p u r x) (packet_sum q v t y)
  rw [h.tsum_prod]
  exact h.prod.hasSum.congr_fun (fun k => (beam_eval hw u v r t x y k).symm)

theorem kernel_hasSum (hw : ∀ k, area w k = area p k * area q k)
    (u v : Slot) (r t : ℝ) (x y : X) :
    HasSum (kernel w u v (t-r) (x-y))
      ((∑' m, conj (packet p u r x m) * packet q v t y m) -
       conj (∑' m, conj (packet p u r x m) * packet q v t y m)) := by
  have h := beam_hasSum hw u v r t x y
  exact h.sub ((Equiv.neg Momentum).hasSum_iff.mpr h.star)

theorem ccr_sum (hw : ∀ k, area w k = area p k * area q k)
    (u v : Slot) (r t : ℝ) (x y : X) :
    HasSum (fun m => conj (packet p u r x m) * packet q v t y m -
      conj (packet q v t y m) * packet p u r x m)
        (∑' k, kernel w u v (t-r) (x-y) k) := by
  rw [(kernel_hasSum hw u v r t x y).tsum_eq]
  exact Fock.skew_sum (packet_sum p u r x) (packet_sum q v t y)
#print axioms beam_eval
#print axioms beam_hasSum
#print axioms kernel_hasSum
#print axioms ccr_sum

end Tidal

end ADM.Slice

import SliceWeylBoundedField

/-! # Exact covariance of the compressed field on the full radiative Hilbert space -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Bounded
open Filter Set
open WaveSharp
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {N n : ℕ} {a b : Mode → ℂ} {x : Core}

theorem project_cov (N : ℕ) (t : ℝ) (y : X) (v : Space) :
    flow (-t) (spatial y (embed (project N v))) =
      embed (project N (flow (-t) (spatial y v))) :=
  congrArg embed (project_move N t y v).symm

theorem B_cov (N : ℕ) (t : ℝ) (y : X)
    (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0) (v : Space) :
    flow (-t) (spatial y (B N a ha h0 v)) =
      B N (shift t y a) (shift_sum t y ha) (fun i => by rw [shift,h0,mul_zero])
        (flow (-t) (spatial y v)) := by
  rw [B_apply,B_apply,project_cov,radiation_shift,project_move N t y v]

private theorem undo (t : ℝ) (v : Space) : flow (-t) (flow t v) = v := by
  rw [← ContinuousLinearMap.mul_apply,← flow_law.add,neg_add_cancel,
    flow_law.zero,ContinuousLinearMap.one_apply]

theorem B_shift (N : ℕ) (t : ℝ)
    (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0) :
    flow (-t) * B N a ha h0 * flow t =
      B N (shift t 0 a) (shift_sum t 0 ha) (fun i => by rw [shift,h0,mul_zero]) := by
  apply ContinuousLinearMap.ext
  intro v
  have h := B_cov N t 0 ha h0 (flow t v)
  rw [spatial_zero,spatial_zero,undo] at h
  exact h

open Smear (Profile)
variable {δ ε : ℝ}

/-- A bounded readout of the unscaled conformal packet. -/
def meter (N : ℕ) (p : Profile δ) (u : Slot) (r : ℝ) (y : X) : Pair.Op Space :=
  B N (packet p u r y) (packet_sum p u r y) (packet_zero p u r y)

theorem meter_sa (N : ℕ) (p : Profile δ) (u : Slot) (r : ℝ) (y : X) :
    IsSelfAdjoint (meter N p u r y) :=
  B_sa N (packet_sum p u r y) (packet_zero p u r y)

theorem meter_norm (N : ℕ) (p : Profile δ) (u : Slot) (r : ℝ) (y : X) :
    ‖meter N p u r y‖ ≤ Real.sqrt ((∑' k, ‖packet p u r y k‖^2) * (4*(N:ℝ)+2)) :=
  B_norm N (packet_sum p u r y) (packet_zero p u r y)

theorem meter_cov (N : ℕ) (p : Profile δ) (u : Slot) (r t : ℝ) (y z : X) (v : Space) :
    flow (-t) (spatial (-z) (meter N p u r y v)) =
      meter N p u (r+t) (y+z) (flow (-t) (spatial (-z) v)) := by
  have h := B_cov N t (-z) (packet_sum p u r y) (packet_zero p u r y) v
  simp only [packet_shift] at h
  exact h

theorem meter_shift (N : ℕ) (p : Profile δ) (u : Slot) (r t : ℝ) (y : X) :
    flow (-t) * meter N p u r y * flow t = meter N p u (r+t) y := by
  apply ContinuousLinearMap.ext
  intro v
  have h := meter_cov N p u r t y 0 (flow t v)
  rw [neg_zero,spatial_zero,add_zero,spatial_zero,undo] at h
  exact h

theorem meter_exact (p : Profile δ) (u : Slot) (r : ℝ) (y : X)
    (hx : Below n x) (hn : n+1 ≤ N) :
    meter N p u r y (embed x) = embed (read p u r y x) :=
  B_exact (packet_sum p u r y) (packet_zero p u r y) hx hn

theorem meter_shift_exact (p : Profile δ) (u : Slot) (r t : ℝ) (y : X)
    (hx : Below n x) (hn : n+1 ≤ N) :
    (flow (-t) * meter N p u r y * flow t) (embed x) = embed (read p u (r+t) y x) := by
  rw [meter_shift,meter_exact p u _ _ hx hn]

#print axioms B_cov
#print axioms B_shift
#print axioms meter_sa
#print axioms meter_norm
#print axioms meter_cov
#print axioms meter_shift
#print axioms meter_shift_exact
end ADM.Slice.Tidal.Fock.Bounded

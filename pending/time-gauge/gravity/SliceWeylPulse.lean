import SliceWeylPulseClosure

/-! # Space and time translations on the torus and individual tidal pulses -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse
open Filter Set
open Bounded
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {n N : ℕ} {a b : Mode → ℂ} {x : Core}

variable (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)

theorem U_norm_le (s : ℝ) : ‖U a ha h0 s‖ ≤ 1 :=
  (U a ha h0 s).opNorm_le_bound zero_le_one fun v => by rw [U_norm,one_mul]

theorem U_cov (s t : ℝ) (y : X) (v : Space) :
    flow (-t) (spatial y (U a ha h0 s v)) =
      U (shift t y a) (shift_sum t y ha) (fun i => by rw [shift,h0,mul_zero]) s
        (flow (-t) (spatial y v)) := by
  let P : Pair.Op Space := flow (-t) * (spatial y).toContinuousLinearMap
  have hz (i : Fin 2) : shift t y a (0,i) = 0 := by rw [shift,h0,mul_zero]
  have hi (N : ℕ) : P * B N a ha h0 = B N (shift t y a) (shift_sum t y ha) hz * P :=
    ContinuousLinearMap.ext (B_cov N t y ha h0)
  refine tendsto_nhds_unique ((P.continuous.tendsto _).comp (U_limit ha h0 s v))
    ((U_limit (shift_sum t y ha) hz s (P v)).congr' (Eventually.of_forall fun N => ?_))
  exact DFunLike.congr_fun (kick_intertwine s (hi N)).symm v

private theorem undo (t : ℝ) (v : Space) : flow (-t) (flow t v) = v := by
  rw [← ContinuousLinearMap.mul_apply,← flow_law.add,neg_add_cancel,
    flow_law.zero,ContinuousLinearMap.one_apply]

theorem U_shift (s t : ℝ) :
    flow (-t) * U a ha h0 s * flow t =
      U (shift t 0 a) (shift_sum t 0 ha) (fun i => by rw [shift,h0,mul_zero]) s := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h := U_cov ha h0 s t 0 (flow t v)
  rw [spatial_zero,spatial_zero,undo] at h
  exact h

open Smear (Profile)
variable {δ : ℝ}

/-- A unitary pulse of strength s at conformal time r and position y. -/
def localUnitary (p : Profile δ) (u : Slot) (s r : ℝ) (y : X) : Pair.Op Space :=
  U (packet p u r y) (packet_sum p u r y) (packet_zero p u r y) s

theorem localUnitary_mem (p : Profile δ) (u : Slot) (s r : ℝ) (y : X) :
    localUnitary p u s r y ∈ unitary (Pair.Op Space) :=
  U_unitary (packet_sum p u r y) (packet_zero p u r y) s

theorem localUnitary_series (p : Profile δ) (u : Slot) (s r : ℝ) (y : X) (x : Core) :
    HasSum (fun k => coefficient (Complex.I * (s:ℂ)) k • embed ((read p u r y ^ k) x))
      (localUnitary p u s r y (embed x)) :=
  U_series (packet_sum p u r y) (packet_zero p u r y) s x

theorem localUnitary_cov (p : Profile δ) (u : Slot) (s r t : ℝ) (y z : X) (v : Space) :
    flow (-t) (spatial (-z) (localUnitary p u s r y v)) =
      localUnitary p u s (r+t) (y+z) (flow (-t) (spatial (-z) v)) := by
  have h := U_cov (packet_sum p u r y) (packet_zero p u r y) s t (-z) v
  simp only [packet_shift] at h
  exact h

theorem localUnitary_shift (p : Profile δ) (u : Slot) (s r t : ℝ) (y : X) :
    flow (-t) * localUnitary p u s r y * flow t = localUnitary p u s (r+t) y := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h := localUnitary_cov p u s r t y 0 (flow t v)
  rw [neg_zero,spatial_zero,add_zero,spatial_zero,undo] at h
  exact h

theorem localUnitary_at_origin (p : Profile δ) (u : Slot) (s t : ℝ) (y : X) (v : Space) :
    localUnitary p u s t y v =
      flow (-t) (spatial (-y) (localUnitary p u s 0 0 (spatial y (flow t v)))) := by
  have h := localUnitary_cov p u s 0 t 0 y (spatial y (flow t v))
  rw [zero_add,zero_add,← spatial_add,neg_add_cancel,spatial_zero,undo] at h
  exact h.symm

/-- Joint continuity in pulse strength, conformal time, position and input vector. -/
theorem localUnitary_joint (p : Profile δ) (u : Slot) :
    Continuous (fun q : ℝ × ℝ × X × Space => localUnitary p u q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  conv => arg 1; ext q; rw [localUnitary_at_origin p u]
  have hs : Continuous (fun q : ℝ × ℝ × X × Space => q.1) := continuous_fst
  have ht : Continuous (fun q : ℝ × ℝ × X × Space => q.2.1) := continuous_fst.comp continuous_snd
  have hy : Continuous (fun q : ℝ × ℝ × X × Space => q.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hv : Continuous (fun q : ℝ × ℝ × X × Space => q.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hlaunch := spatial_joint.comp (hy.prodMk (flow_law.joint.comp (ht.prodMk hv)))
  have hphase := (U_joint (packet_sum p u 0 0) (packet_zero p u 0 0)).comp (hs.prodMk hlaunch)
  have h := flow_law.joint.comp (ht.neg.prodMk (spatial_joint.comp (hy.neg.prodMk hphase)))
  simp only [Function.comp_def] at h
  unfold localUnitary
  exact h

#print axioms U_cov
#print axioms U_shift
#print axioms localUnitary_mem
#print axioms localUnitary_series
#print axioms localUnitary_cov
#print axioms localUnitary_shift
#print axioms localUnitary_joint

end ADM.Slice.Tidal.Fock.Pulse

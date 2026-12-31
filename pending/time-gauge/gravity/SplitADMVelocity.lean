import SplitADMNormal

/-!
Explicit polynomial metric velocity from varying the momenta. This
calculation works also when the metric has zero determinant.
-/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def qdot (a P : Tensor R) (f : R) : Tensor R :=
  (2 * f * det a ^ 2) • (both a P - (half R * pair a P) • a)

theorem qdot_sym {a P : Tensor R} (ha : Sym a) (hp : Sym P) (f : R) :
    Sym (qdot a P f) := by
  intro i j
  simp only [qdot, Pi.smul_apply, Pi.sub_apply, both_sym a hp i j, ha i j]

private theorem lower_line (a P Y : Tensor R) :
    TracksT (fun t : ℝ => both a (P+t • Y)) (jetT (both a P) (both a Y)) := by
  have h : TracksT (fun _ => a) (jetT a 0) := fun i j => Tracks.const _
  have k := h.act ((TracksT.line P Y).act h.transpose)
  rw [lowered_eq, lowered_zero] at k
  simpa only [both_act] using k

theorem p_derivative (a P Y : Tensor R) (ha : Sym a) (f : R) :
    HasDerivAt (fun t : ℝ => avg (f * density chart a (P+t • Y)))
      (avg (pair Y (qdot a P f))) 0 := by
  have h : TracksT (fun _ => a) (jetT a 0) := fun _ _ => Tracks.const _
  have p := TracksT.line P Y
  have tr := h.pair p
  have k := (p.pair (lower_line a P Y)).sub ((Tracks.const (half R)).mul (tr.mul tr))
  have d := ((Tracks.const f).mul (((Tracks.const (det a ^ 2)).mul k).add
    (Tracks.const (potentialNum chart a)))).average
  rw [jetPair_eq, jetPair_eq] at d
  simp only [jetMul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    zero_mul, zero_add, add_zero, zero_pair, pair_both a P Y ha, pair_comm a Y] at d
  rw [qdot, pair_mul, pair_sub, pair_mul]
  simp only [density, kineticNum, pow_two] at d ⊢
  convert d using 2
  ring

theorem normal_velocity (x : Data) (f : R) :
    slope (normal f) x true = qdot (metric x) (momentum x) f := by
  apply tensor_separates
  intro Y
  have h := gen_derivative (normal f) x 0 Y
  simp only [gen, val_normal, metric_line, momentum_line, project_zero, smul_zero, add_zero,
    pair_zero, zero_add] at h
  have e := h.unique (p_derivative _ _ (project Y) (metric_sym x) f)
  rw [project_pair (qdot_sym (metric_sym x) (momentum_sym x) f), pair_comm Y] at e
  exact e

#print axioms qdot_sym
#print axioms p_derivative
#print axioms normal_velocity

end ADM.SplitADM

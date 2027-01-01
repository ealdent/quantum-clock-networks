import HalfUnitaryMomentum
import HalfUnitaryControl
import HalfUnitaryWeyl

/-! # Strong continuity of translations in the Cameron–Martin norm -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace Filter
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000

theorem translation_bound (f : R) (p : P) :
    ‖T f (embed p) - embed p‖ ≤ ‖drift f p‖ := by
  have e := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun x _ => (T_deriv f p x).hasDerivWithinAt)
    (C := ‖drift f p‖)
    (by intro x _; rw [LinearIsometryEquiv.norm_map])
  simpa only [zero_smul,one_smul,T_zero] using e

variable {ι : Type*} {l : Filter ι} {F : ι → R} {f : R}

private theorem B_tendsto (h : Tendsto (fun t => variance (F t)) l (𝓝 0)) (g : R) :
    Tendsto (fun t => B g (F t)) l (𝓝 0) := by
  have hv : Tendsto (fun t => embed (field (F t))) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [mul_one] using field_tendsto h 1
  have k := (tendsto_const_nhds (x:=embed (field g))).inner (𝕜:=ℂ) hv
  simpa only [embed_field,inner_zero_right] using k

theorem d_tendsto (h : Tendsto (fun t => variance (F t)) l (𝓝 0)) (p : P) :
    Tendsto (fun t => embed (d (F t) p)) l (𝓝 0) := by
  suffices e : ∀ q, Tendsto (fun t => embed (q * d (F t) p)) l (𝓝 0) by
    simpa only [one_mul] using e 1
  induction p using polys_induction with
  | constant z => intro q; simp only [d_lit,mul_zero,map_zero]; exact tendsto_const_nhds
  | add p r ih ik =>
    intro q
    simp only [map_add,mul_add]
    simpa only [zero_add] using (ih q).add (ik q)
  | step g p ih =>
    intro q
    have k := ((B_tendsto h g).smul (tendsto_const_nhds (x:=embed (q*p)))).add (ih (q * field g))
    simp only [d_step,mul_add,mul_smul_comm,map_add,map_smul]
    simpa only [zero_smul,zero_add,mul_assoc] using k

theorem drift_tendsto (h : Tendsto (fun t => variance (F t)) l (𝓝 0)) (p : P) :
    Tendsto (fun t => drift (F t) p) l (𝓝 0) := by
  have k := ((tendsto_const_nhds (x:=(1/2:ℂ))).smul
    (tendsto_zero_iff_norm_tendsto_zero.mpr (field_tendsto h p))).sub (d_tendsto h p)
  simpa only [drift,smul_zero,sub_zero] using k

theorem T_tendsto (h : Tendsto (fun t => variance (F t - f)) l (𝓝 0)) (x : Space) :
    Tendsto (fun t => T (F t) x) l (𝓝 (T f x)) := by
  refine strong_of_tests (fun t => T (F t)) (T f) ?_ x
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [T,Orbit.distance]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => translation_bound (F t-f) p)
    (tendsto_zero_iff_norm_tendsto_zero.mp (drift_tendsto h p))

theorem T_strong (x : Space) : Continuous (fun f : Lapse => T (profile f) x) := by
  refine continuous_iff_continuousAt.mpr fun f => T_tendsto (f:=profile f) (F:=profile) ?_ x
  simp_rw [← map_sub,lapse_variance]
  simpa using (((continuous_id.sub (continuous_const (y:=f))).norm.pow 2).tendsto f)

#print axioms T_tendsto
#print axioms T_strong
end ADM.Quantum.HalfFock

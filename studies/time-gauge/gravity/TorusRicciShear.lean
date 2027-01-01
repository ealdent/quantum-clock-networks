import TorusRicciEquation

/-! # A changing shear reading forces anisotropic extrinsic curvature -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open TorusMetric
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open LatticeLift
variable {b : Gauge u} {γ : ℝ → State} {t ε : ℝ}

private theorem scalar_motion (h : Trajectory u d ε γ) (ht : t ∈ Ioo (-ε) ε)
    (x : Point) {r : ℝ} (hk : (data b γ x).K t = r • (1:M)) :
    b.metric (γ t) = (2 * (data b γ x).N t * r) • u.q (γ t) := by
  have hc := (on_path h b ht x).self_of_nhds
  have hq := hc.metric
  rw [Slice.lowered,hk,Matrix.mul_smul,mul_one,smul_smul] at hq
  funext i j
  apply eval_ext
  intro y
  have he (z : ℝ) (hz : z ∈ Ioo (-ε) ε) :
      eval y (u.q (γ z) i j) = eval x (u.q (γ z) i j) := by
    have he' := LatticeChart.constant_entry
      (fun v => ((h.pure z hz).metric_shift (h.inside z hz) v).symm) i j
    rw [he',map_smul,map_smul,map_one,map_one]
  have hd := (h.adm b ht).metric i j y
  rw [b.metric_eq] at hd
  have hx := hd.unique ((hq i j).congr_of_eventuallyEq
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono he))
  rw [hx,Matrix.smul_apply]
  conv_rhs => rw [Pi.smul_apply,Pi.smul_apply,map_smul,he t ht]
  rfl

private theorem scale_only (hd : Ball s u.t d) {r : ℝ}
    (hm : b.metric d = r • u.q d) : b.speed d = 0 := by
  have he := congrArg avg (b.trace hd)
  rw [hm,pair_rate,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  have hn : avg (pair delta (u.q d)) ≠ 0 := by
    have hx := scale_exact hd
    intro hh
    rw [scaleSquared,hh,zero_div] at hx
    exact (Real.exp_pos _).ne hx
  have hr := mul_right_cancel₀ hn he
  rw [hr,b.advance] at hm
  funext i j
  apply eval_ext
  intro x
  have hz := congrArg (fun B : Tensor R => eval x (B i j)) hm
  simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul,add_eq_left] at hz
  rw [Pi.zero_apply,Pi.zero_apply,map_zero]
  exact (mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne'

theorem non_scalar {j : Fin 5} {p : ℝ}
    (h : Clock u j p ε γ) (b : Gauge u) (ht : t ∈ Ioo (-ε) ε) (x : Point) (r : ℝ) :
    (data b γ x).K t ≠ r • (1:M) := by
  intro hk
  have hs := scale_only (h.inside t ht) (scalar_motion h.toTrajectory ht x hk)
  have hp := (half_pos h.forward).trans_le (h.rates t ht).1
  rw [← b.velocity (h.inside t ht),hs,pair_zero,map_zero] at hp
  exact lt_irrefl _ hp

#print axioms non_scalar
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein

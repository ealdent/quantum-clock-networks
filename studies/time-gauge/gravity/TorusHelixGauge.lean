import TorusHelixRoot
import TorusMetricClock

/-! # Gauge fixing in the helical family -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {A B : Tensor R} {x y : R}

open TorusMetric
open TorusModuli.Hamilton (motion)
open LatticeLift (pair_rate)

structure Prepared (u : Atlas s c) (y : Params) : Prop where
  ball : Ball s u.t (lift y)
  shifted : Shape (u.P (lift y))

theorem prepared_near (u : Atlas s c) : ∀ᶠ y in 𝓝 (origin s), Prepared u y :=
  (momentum_near u).mono fun _ h => ⟨h.1,h.2⟩

theorem motion_shape {P : Tensor R} (hq : Shape (g z).q) (hp : Shape P)
    (hN : Scalar x) : Shape (motion z x 0 P) := by
  have he : lie chart (0 : Vec R) (g z).q = 0 := by
    funext i j; simp [lie]
  have hw : Scalar (2*(g z).w) := by
    rw [two_mul]
    exact (scalar_w hq).add (scalar_w hq)
  rw [motion,he,add_zero]
  exact (((hq.both hp).sub (hq.smul (scalar_half.mul (hq.pair hp)))).smul hw).smul hN

namespace Prepared
variable {y : Params} (h : Prepared u y) (b : Gauge u)
include h

theorem physical : Shape (u.W (lift y)).P := by
  have hq := metric_shape h.ball
  change Shape (c • (volumeCovector (u.z (lift y)) 1).1 + u.P (lift y))
  exact (((shape_inverse hq).smul ((scalar_one.mul scalar_half).mul (scalar_v hq))).scale c).add
    h.shifted

theorem rate_exists :
    ∃ r, Admissible u (lift y) r 1 0 := by
  let d := lift y
  let M := motion (u.z d) 1 0 (u.W d).P
  have hq : Shape (u.q d) := metric_shape h.ball
  have ht : Shape M := motion_shape hq h.physical scalar_one
  have hδ : eval 0 (pair delta (u.q d)) ≠ 0 := by
    change eval 0 (pair delta (g (u.z (lift y))).q) ≠ 0
    rw [metric h.ball,screw_trace,eval_constField]
    convert (show 3 * Real.exp (2*y.1) ≠ 0 by positivity) using 1
    ring
  let r := eval 0 (pair delta M) / (2 * eval 0 (pair delta (u.q d)))
  let C := M - (2*r:ℝ) • u.q d
  have hc : Shape C := ht.sub (hq.scale _)
  have he : pair delta C = 0 := by
    apply eval_ext; intro p
    rw [scalar_iff.mp (shape_delta.pair hc) p,map_zero]
    unfold C r
    rw [pair_sub,pair_rate,map_sub,map_smul,smul_eq_mul]
    field_simp
    ring
  let t := Real.exp (2*d.1)
  have hn : t ≠ 0 := (Real.exp_pos _).ne'
  refine ⟨r,t⁻¹ • C,⟨(hc.scale _).sym,?_,(hc.scale _).div⟩,?_⟩
  · rw [pair_rate,he,smul_zero]
  change M = (2*r:ℝ) • u.q d + t • t⁻¹ • C
  rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
  exact (add_sub_cancel _ _).symm

theorem lapse_shift : Scalar (b.N (lift y)) ∧ b.shift (lift y) = 0 := by
  obtain ⟨r,hr⟩ := h.rate_exists
  obtain ⟨hn,hx⟩ := (b.lapse_shift h.ball r 1 0).mp hr
  have hne : r ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hn
    exact one_ne_zero hn
  have he : (0 : Vec R) = r • b.shift (lift y) :=
    TorusLapse.with_mean hx (by intro j; rw [Pi.zero_apply,Pi.smul_apply,map_zero,map_smul,
      b.zero,smul_zero])
  have hN : r⁻¹ • (1 : R) = b.N (lift y) := by
    rw [hn,smul_smul,inv_mul_cancel₀ hne,one_smul]
  exact ⟨hN ▸ scalar_one.scale _,(smul_eq_zero.mp he.symm).resolve_left hne⟩

theorem direction :
    Shape (motion (u.z (lift y)) (b.N (lift y)) (b.shift (lift y)) (u.W (lift y)).P) := by
  rw [(h.lapse_shift b).2]
  exact motion_shape (metric_shape h.ball) h.physical (h.lapse_shift b).1

theorem speed : Shape (b.speed (lift y)) := by
  let d := lift y
  have ht : Shape (b.metric d) := by rw [← b.metric_eq]; exact h.direction b
  have he : Real.exp (2*d.1) • b.speed d = b.metric d - (2:ℝ) • u.q d := by
    rw [b.advance,add_sub_cancel_left]
  have hs := ht.sub ((metric_shape h.ball).scale 2)
  change Shape (b.metric d - (2:ℝ) • u.q d) at hs
  rw [← he] at hs
  have ha := hs.scale (Real.exp (2*d.1))⁻¹
  rw [smul_smul,inv_mul_cancel₀ (Real.exp_pos _).ne',one_smul] at ha
  exact ha

end Prepared

#print axioms Prepared.lapse_shift
#print axioms Prepared.speed

end ADM.Quantum.TorusAtlas.Helix

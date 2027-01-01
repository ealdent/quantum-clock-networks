import TorusMotionIdentityMean
import TorusMotionIdentitySlope

/-! # Projected Einstein equations on the wave fibre -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open Real (exp)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {X A B P : Tensor R}
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 560000

open LatticeLift (flux flux_mean)
open LatticeChart (scalarEq vectorEq)
open TorusAtlas.Complementary (mid scalar_polar)

theorem alpha_ne_zero {c : ℝ} (hc : c ≠ 0) (r : ℝ) : alpha c r ≠ 0 :=
  mul_ne_zero (div_ne_zero (by norm_num) hc) (Real.exp_pos _).ne'

theorem scalar_reading (hd : Ball s u.t d) :
    pair (g (u.core d)).q (u.P d) =
      alpha c d.1 • (kappa (u.core d) (u.P d) (u.P d) -
        (g (u.core d)).v * (g (u.core d)).ric) :=
  sub_eq_zero.mp (u.scalar hd)

theorem scalar_low (hd : Ball s u.t d) :
    pair (g (u.core (low d))).q (u.P (low d)) =
      alpha c d.1 • kappa (u.core (low d)) (u.P (low d)) (u.P (low d)) := by
  have h := scalar_reading (low_ball hd)
  rw [low_ric hd,mul_zero,sub_zero] at h
  exact h

/-- Exact coefficient of the scalar equation polarized in momentum only. -/
def scalarTest (u : Atlas s c) (d : TorusAtlas.State) :=
  (g (u.core d)).q - alpha c d.1 •
    TorusMetric.bend (u.core d) (mid (u.P d) (u.P (low d)))

def scalarSource (u : Atlas s c) (d : TorusAtlas.State) :=
  -pair (waveQ d) (u.P (low d)) + alpha c d.1 •
    (diffK (u.core d) (u.core (low d)) (u.P (low d)) (u.P (low d)) -
      (g (u.core d)).v * (g (u.core d)).ric)

theorem scalar_wave (hd : Ball s u.t d) :
    pair (waveP u d) (scalarTest u d) = scalarSource u d := by
  rw [waveP,scalarTest,← scalar_polar,show scalarEq (u.core d) (alpha c d.1) (u.P d) = 0
    from u.scalar hd,scalarEq,scalarSource,diffK]
  rw [show pair (g (u.core d)).q (u.P (low d)) =
      pair (g (u.core (low d))).q (u.P (low d)) + pair (waveQ d) (u.P (low d))
      from by rw [split_metric hd,add_pair], scalar_low hd]
  unfold kappa
  simp only [smul_sub]
  abel

theorem curvature_wave (hd : Ball s u.t d) :
    EinsteinVertex.action (u.core d) = TorusStaticCurv.coeff (u.core d) (waveQ d) := by
  have h : EinsteinVertex.gradient (g (u.core (low d))).q = 0 :=
    funext fun k => funext fun i => funext fun j => low_q_const hd i j k
  simpa only [one_pow,one_mul] using TorusStaticCurv.action_eq (p := u.core (low d))
    (q := u.core d) (X := waveQ d) (t := 1) h (by rw [one_smul,split_metric hd])

#print axioms alpha_ne_zero
#print axioms scalar_reading
#print axioms scalar_low
#print axioms scalar_wave
#print axioms curvature_wave
end ADM.Quantum.Motion

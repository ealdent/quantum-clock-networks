import GowdyVolumeChartConservation
import GowdyVolumeChartJoint
import GowdyVolumeChartRoot

/-! # Local volume chart for the signed flow

The two flux amplitudes satisfy a pointwise conservation law. For data
inside the readout band the same squared norm is the exact crossing
rate of the cumulative probability. The polarized form is independent
of the chosen continuous factor of the positive coefficient. -/

noncomputable section
namespace ADM.Gowdy.VolumeChart
open Filter History MeasureTheory Set VolumeProp VolumeTrace VolumeFlow VolumeCurrent
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {A : Model E} {x z w : Kin E} {R : ℝ}

theorem pair_current (G : Factor A F) (R a b c : ℝ) (x z y u : Kin E) :
    ⟪f A R a x b c,f A R a y b c⟫_ℂ + ⟪g G R a z b c,g G R a u b c⟫_ℂ =
      (α:ℂ) * ⟪T R c ((history A).U a b x),T R c ((history A).U a b y)⟫_ℂ +
      ⟪T R c ((history A).U a b z),A.C b (T R c ((history A).U a b u))⟫_ℂ := by
  rw [f,f,g,g,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,
    ← Complex.ofReal_mul,Real.mul_self_sqrt α_pos.le,← G.square_apply,
    ContinuousLinearMap.adjoint_inner_right]

theorem local_balance (G : Factor A F) (R a b c : ℝ) (hz : TimesK z x) (hw : TimesK x w) :
    deriv (fun t => ‖T R c ((history A).U a t x)‖^2) b +
      deriv (fun t => ‖f A R a x b t‖^2 + ‖g G R a z b t‖^2) c = 0 := by
  simp_rw [norm_current]
  exact conservation A R a b c hz hw

theorem crossing_rate (G : Factor A F) (a b c : ℝ) (hz : TimesK z x) (hw : TimesK x w)
    (hx : Band R x) (hb : Band R z) :
    HasDerivAt (fun t => ‖left c (ArealFourier.fourier ((history A).U a t x))‖^2)
      (-(‖f A R a x b c‖^2 + ‖g G R a z b c‖^2)) b := by
  rw [norm_current]
  exact cumulative_rate A a b hz hw hx hb c

#print axioms pair_current
#print axioms local_balance
#print axioms crossing_rate

end ADM.Gowdy.VolumeChart

import GowdyVolumeFlowProduct

/-! # The full geometric evolution has a strong Schrödinger derivative -/
noncomputable section
namespace ADM.Gowdy.VolumeFlow
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealWindow Set
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped ComplexConjugate
variable {c t : ℝ} {f : ℝ → Kin E} {u v x z : Kin E} {P C : E →L[ℂ] E}

variable [CompleteSpace E]
open VolumeProp
variable (A : Model E)

/-- The multiplication relation, independent of all representative choices. -/
def TimesK (x y : Kin E) : Prop := ∀ᵐ k : ℝ, (k:ℂ) • x k = y k

theorem preserved (a b : ℝ) (h : TimesK x z) :
    TimesK ((history A).U a b x) ((history A).U a b z) := by
  change TimesK (total A a b x) (total A a b z)
  filter_upwards [h,total_ae A a b x,total_ae A a b z] with k hk h₁ h₂
  rw [h₁,h₂,← hk,map_smul,smul_comm]

theorem shift_along (a b : ℝ) (h : TimesK x z) :
    HasDerivAt (fun t => shift (3/4*(t-a)) (ArealFourier.fourier x))
      ((3/4:ℝ) • (Complex.I • shift (3/4*(b-a)) (ArealFourier.fourier z))) b := by
  have hd : HasDerivAt (fun t => 3/4*(t-a)) (3/4) b := by
    simpa only [mul_one] using (((hasDerivAt_id' b).sub_const a).const_mul (3/4 : ℝ))
  exact (VolumeShift.derivative_at h _).scomp b hd

omit [CompleteSpace E] in
theorem moving_continuous (a : ℝ) :
    Continuous (fun t : ℝ × Kin E => shift (3/4*(t.1-a)) t.2) := by
  have hc : Continuous (fun t : ℝ × Kin E => (3/4*(t.1-a),t.2)) :=
    (continuous_const.mul (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have ht := (shift_joint (E := E)).comp hc
  exact ht

theorem position_rate (a b : ℝ) {w : Kin E} (hz : TimesK z x) (hw : TimesK x w) :
    HasDerivAt (fun t => ArealFourier.fourier ((history A).U a t x))
      ((-Complex.I) • (Lift (A.P b) (ArealFourier.fourier ((history A).U a b x)) +
        Lift (A.C b) (ArealFourier.fourier ((history A).U a b z))) +
        (3/4:ℝ) • (Complex.I • ArealFourier.fourier ((history A).U a b w))) b := by
  have hv : HasDerivAt (fun t => (dynamics A).U a t x) ((-Complex.I) •
      (Lift (A.P b) ((dynamics A).U a b x) + Lift (A.C b) ((dynamics A).U a b z))) b :=
    dynamics_derivative A a b hz
  have hd := varying_unitary (fun t => shift (3/4*(t-a))) (moving_continuous a)
    (fourier_rate hv) (shift_along a b (domain_preserved A a b hw))
  simp only [map_smul,map_add,← lift_shift] at hd
  simp_rw [in_position]
  exact hd

#print axioms TimesK
#print axioms preserved
#print axioms shift_along
#print axioms moving_continuous
#print axioms position_rate

end ADM.Gowdy.VolumeFlow

import GowdyVolumeFlowRate

/-! # The probability derivative is a translation derivative of a positive weighted mass -/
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

theorem same_inner (hP : IsSelfAdjoint P) (x : Kin E) :
    (⟪x, Lift P x⟫_ℂ).im = 0 := by
  have h : conj (⟪x,Lift P x⟫_ℂ) = ⟪x,Lift P x⟫_ℂ :=
    (inner_conj_symm (Lift P x) x).trans (lift_symmetric P hP x x)
  have e := congrArg Complex.im h
  rw [Complex.conj_im] at e
  linarith

theorem current_identity (hP : IsSelfAdjoint P) (x z : Kin E) (c : ℝ) :
    (⟪left c x,left c ((-Complex.I) • (Lift P x + Lift C z))⟫_ℂ).re =
      (⟪left c (Complex.I • x),Lift C (left c z)⟫_ℂ).re := by
  rw [map_smul,map_smul,map_add]
  have h (A : E →L[ℂ] E) (v : Kin E) : left c (Lift A v) = Lift A (left c v) :=
    (lift_event A _ _).symm
  rw [h P,h C,inner_smul_right,inner_smul_left,Complex.conj_I,inner_add_right,
    neg_mul,neg_mul,Complex.neg_re,Complex.neg_re,Complex.I_mul_re,Complex.I_mul_re,
    Complex.add_im,same_inner hP,zero_add]

/-- No sign restriction on k, no commutativity assumption, and no derivative
of the spectral projections. This is an identity of derivatives of scalar norms. -/
theorem flux (hP : IsSelfAdjoint P) (hC : IsSelfAdjoint C)
    (ht : HasDerivAt f ((-Complex.I) • (Lift P (f t) + Lift C z)) t)
    (hz : HasDerivAt (fun r => shift r z) (Complex.I • f t) 0) (c : ℝ) :
    deriv (fun b => ‖left c (f b)‖^2) t =
      deriv (fun r => weight C c (shift r z)) 0 := by
  rw [(mass_rate ht c).deriv,(weight_rate hC hz c).deriv,shift_zero,current_identity hP]

theorem nonpositive (hP : IsSelfAdjoint P) (hC : IsSelfAdjoint C)
    (hc : ∀ v, 0 ≤ (⟪v,C v⟫_ℂ).re)
    (ht : HasDerivAt f ((-Complex.I) • (Lift P (f t) + Lift C z)) t)
    (hz : HasDerivAt (fun r => shift r z) (Complex.I • f t) 0) (c : ℝ) :
    deriv (fun b => ‖left c (f b)‖^2) t ≤ 0 := by
  rw [flux hP hC ht hz]
  exact (weight_antitone C hc c z).deriv_nonpos

#print axioms same_inner
#print axioms current_identity
#print axioms flux
#print axioms nonpositive

end ADM.Gowdy.VolumeFlow

import GowdyVolumeFlowWindow

/-! # Derivatives of cumulative probability and radiation weight -/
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

theorem compose {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A : X →L[ℂ] Y)
    {y : ℝ → X} {w : X} (h : HasDerivAt y w t) :
    HasDerivAt (fun b => A (y b)) (A w) t :=
  (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem real_inner_rate {g : ℝ → Kin E} (h : HasDerivAt f u t) (k : HasDerivAt g v t) :
    HasDerivAt (fun r => (⟪f r,g r⟫_ℂ).re)
      ((⟪f t,v⟫_ℂ).re + (⟪u,g t⟫_ℂ).re) t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.inner ℂ k)

theorem inner_flip (x y : Kin E) : (⟪x,y⟫_ℂ).re = (⟪y,x⟫_ℂ).re := by
  rw [← inner_conj_symm y x,Complex.conj_re]

theorem mass_rate (h : HasDerivAt f u t) (c : ℝ) :
    HasDerivAt (fun r => ‖left c (f r)‖^2)
      (2 * (⟪left c (f t),left c u⟫_ℂ).re) t := by
  have hv := real_inner_rate (compose (left c) h) (compose (left c) h)
  rw [inner_flip (left c u),← two_mul] at hv
  have hs (x : Kin E) : (⟪x,x⟫_ℂ).re = ‖x‖^2 := by
    exact inner_self_eq_norm_sq (𝕜 := ℂ) x
  simp only [hs] at hv
  exact hv

variable [CompleteSpace E]

theorem weight_rate (hC : IsSelfAdjoint C) (h : HasDerivAt f u t) (c : ℝ) :
    HasDerivAt (fun r => weight C c (f r))
      (2 * (⟪left c u,Lift C (left c (f t))⟫_ℂ).re) t := by
  have hh := compose (left c) h
  have hd := real_inner_rate hh (compose (Lift C) hh)
  rw [← lift_symmetric C hC,inner_flip (Lift C (left c (f t))),← two_mul] at hd
  exact hd

#print axioms compose
#print axioms real_inner_rate
#print axioms inner_flip
#print axioms mass_rate
#print axioms weight_rate

end ADM.Gowdy.VolumeFlow

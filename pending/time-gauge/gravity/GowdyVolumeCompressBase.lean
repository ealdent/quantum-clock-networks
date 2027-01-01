import GowdyArealHardy

/-! # Half-line detection in the Fourier representation

Here the positive half-line projection `ArealHardy.pos` acts on the original
variable. The Fourier transform to the readout coordinate is forward. -/

noncomputable section
namespace ADM.Gowdy.VolumeCompress
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow ArealHardy
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The sharp half-line event conjugated back by the forward Fourier transform. -/
def Q (c : ℝ) : Kin E →L[ℂ] Kin E :=
  fourier.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((event (measurableSet_Ioi (a := c))).comp fourier.toLinearIsometry.toContinuousLinearMap)

/-- Its positive-frequency compression on the full ambient space. -/
def A (c : ℝ) : Kin E →L[ℂ] Kin E := pos.comp ((Q c).comp pos)

theorem Q_apply (c : ℝ) (x : Kin E) :
    Q c x = fourier.symm (event (measurableSet_Ioi (a := c)) (fourier x)) := rfl

theorem A_apply (c : ℝ) (x : Kin E) : A c x = pos (Q c (pos x)) := rfl

theorem Q_inner (c : ℝ) (x y : Kin E) :
    ⟪Q c x,y⟫_ℂ = ⟪x,Q c y⟫_ℂ := by
  rw [← fourier.inner_map_map (Q c x) y,← fourier.inner_map_map x (Q c y),Q_apply,Q_apply,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,event_inner]

theorem Q_idem (c : ℝ) (x : Kin E) : Q c (Q c x) = Q c x := by
  rw [Q_apply,Q_apply,LinearIsometryEquiv.apply_symm_apply,event_idem]

theorem Q_coefficient (c : ℝ) (x y : Kin E) :
    ⟪x,Q c y⟫_ℂ = ∫ q in Ioi c, ⟪fourier x q,fourier y q⟫_ℂ := by
  rw [← fourier.inner_map_map x (Q c y),Q_apply,
    LinearIsometryEquiv.apply_symm_apply,event_coefficient]

theorem A_inner (c : ℝ) (x y : Kin E) :
    ⟪A c x,y⟫_ℂ = ⟪x,A c y⟫_ℂ := by
  rw [A_apply,A_apply,pos_inner,Q_inner,pos_inner]

theorem A_defect (c : ℝ) {x : Kin E} (hx : pos x = x) :
    (⟪x,A c x - A c (A c x)⟫_ℂ).re = ‖neg (Q c x)‖^2 := by
  have h₁ : (⟪x,A c (A c x)⟫_ℂ).re = ‖A c x‖^2 := by
    rw [← A_inner]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h₂ : (⟪x,A c x⟫_ℂ).re = ‖Q c x‖^2 := by
    rw [A_apply,← pos_inner,hx,← inner_self_eq_norm_sq (𝕜 := ℂ),Q_inner,Q_idem]
    rfl
  rw [inner_sub_right,Complex.sub_re,h₁,h₂,A_apply,hx]
  linarith [pos_neg_sq (Q c x)]

#print axioms Q
#print axioms A
#print axioms Q_apply
#print axioms A_apply
#print axioms Q_inner
#print axioms Q_idem
#print axioms Q_coefficient
#print axioms A_inner
#print axioms A_defect

end ADM.Gowdy.VolumeCompress

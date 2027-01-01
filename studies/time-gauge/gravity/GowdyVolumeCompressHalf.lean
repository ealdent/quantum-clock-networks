import GowdyVolumeCompressWitness

/-! # Quantitative failure of sharpness at every threshold

These normalized pulses give a crossing probability of exactly one half.
The real expectation of the idempotence defect is at least 1/π². -/

noncomputable section
namespace ADM.Gowdy.VolumeCompress
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow ArealHardy
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem A_mean (c : ℝ) (x : Kin E) :
    (⟪x,A c x⟫_ℂ).re = ‖Q c (pos x)‖^2 := by
  rw [A_apply,← pos_inner,← inner_self_eq_norm_sq (𝕜 := ℂ),Q_inner,Q_idem]
  rfl

private theorem half_mass (v : E) : ‖Q 0 (tensor pulse v)‖^2 = ‖v‖^2/2 := by
  let z := tensor (Weyl.fourier pulse) v
  have he : (fun q : ℝ => ‖z (-q)‖^2) =ᵐ[volume] fun q => ‖z q‖^2 := by
    have h : ⇑z =ᵐ[volume] fun q => response q • v := by
      filter_upwards [tensor_ae (Weyl.fourier pulse) v,fourier_pulse] with q hz hq
      dsimp only [z]
      rw [hz,hq]
    filter_upwards [h,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp h]
      with q hq hr
    change z (-q) = response (-q) • v at hr
    rw [hr,hq,norm_smul,norm_smul,← Complex.norm_conj (response (-q)),response_conj]
  have he' : (∫ q in Ioi (0:ℝ), ‖z q‖^2) = ∫ q in Iic (0:ℝ), ‖z q‖^2 := by
    have h := integral_comp_neg_Ioi 0 (fun q : ℝ => ‖z q‖^2)
    rw [neg_zero] at h
    exact (integral_congr_ae (he.symm.filter_mono ae_restrict_le)).trans h
  have ht := integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) (integrable_norm_sq z)
  rw [compl_Ioi,← he',integral_norm_sq,show ‖z‖ = ‖v‖ by
    rw [show z = tensor (Weyl.fourier pulse) v from rfl,tensor_norm,
      LinearIsometryEquiv.norm_map,pulse_norm,one_mul]] at ht
  rw [Q_apply,LinearIsometryEquiv.norm_map,fourier_tensor,event_norm_sq]
  exact eq_div_of_mul_eq (by norm_num) ((mul_two _).trans ht)

theorem incoming_probability (c : ℝ) (v : E) :
    (⟪incoming c v,A c (incoming c v)⟫_ℂ).re = ‖v‖^2/2 := by
  have h := Q_modulate 0 c (tensor pulse v)
  rw [zero_add] at h
  rw [A_mean,incoming_pos,incoming,h,LinearIsometryEquiv.norm_map,half_mass]

theorem incoming_defect (c : ℝ) {v : E} (hv : ‖v‖ = 1) :
    (1 / Real.pi)^2 ≤ (⟪incoming c v,A c (incoming c v) -
      A c (A c (incoming c v))⟫_ℂ).re := by
  rw [A_defect c (incoming_pos c v)]
  exact pow_le_pow_left₀ (by positivity) (leakage c hv) 2

theorem incoming_not_idempotent (c : ℝ) {v : E} (hv : ‖v‖ = 1) :
    A c (A c (incoming c v)) ≠ A c (incoming c v) := by
  intro he
  have h := incoming_defect c hv
  rw [he,sub_self,inner_zero_right,Complex.zero_re] at h
  exact (show 0 < (1 / Real.pi)^2 by positivity).not_ge h

variable [Nontrivial E]

theorem witness (c : ℝ) :
    ∃ x : Kin E, ‖x‖ = 1 ∧ pos x = x ∧ (1 / Real.pi)^2 ≤ (⟪x,A c x - A c (A c x)⟫_ℂ).re := by
  obtain ⟨v,hv⟩ := unit_value (E := E)
  exact ⟨incoming c v,(incoming_norm c v).trans hv,incoming_pos c v,incoming_defect c hv⟩

theorem not_idempotent (c : ℝ) :
    ∃ x : Kin E, ‖x‖ = 1 ∧ pos x = x ∧ A c (A c x) ≠ A c x := by
  obtain ⟨v,hv⟩ := unit_value (E := E)
  exact ⟨incoming c v,(incoming_norm c v).trans hv,incoming_pos c v,incoming_not_idempotent c hv⟩

theorem not_idempotent_pos (c : ℝ) :
    ∃ x : Kin E, ‖x‖ = 1 ∧ pos x = x ∧ pos (Q c (pos (Q c x))) ≠ pos (Q c x) := by
  obtain ⟨x,hx,hp,h⟩ := not_idempotent (E := E) c
  rw [A_apply,A_apply,hp,pos_eq (pos_positive _)] at h
  exact ⟨x,hx,hp,h⟩

theorem operator_gap (c : ℝ) :
    (1 / Real.pi)^2 ≤ ‖A (E := E) c - (A c).comp (A c)‖ := by
  obtain ⟨x,hx,_,h⟩ := witness (E := E) c
  let D := A (E := E) c - (A c).comp (A c)
  change (1 / Real.pi)^2 ≤ (⟪x,D x⟫_ℂ).re at h
  exact h.trans ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
    rw [hx,one_mul]
    exact (D.le_opNorm x).trans_eq (by rw [hx,mul_one]))))

#print axioms A_mean
#print axioms incoming_probability
#print axioms incoming_defect
#print axioms incoming_not_idempotent
#print axioms witness
#print axioms not_idempotent
#print axioms not_idempotent_pos
#print axioms operator_gap

end ADM.Gowdy.VolumeCompress

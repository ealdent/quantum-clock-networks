import SliceHardyLocalizeTent

/-! # Quantitative symmetric Fourier truncation of a compact packet -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

namespace Tent

variable {R α : ℝ}

private theorem truncate (hR : 0 < R) {x v : H}
    (hd : HasDerivAt (fun t => Shift.U t x) v 0) :
    ∃ y : H, Shift.Supported (Icc (-R) R) (fourier y) ∧ ‖y-x‖ ≤ ‖v‖ / R := by
  let g := fourier x
  let f := ((Lp.memLp g).indicator (measurableSet_Icc (a := -R) (b := R))).toLp _
  have hf : ⇑f =ᵐ[volume] (Icc (-R) R).indicator (⇑g) := MemLp.coeFn_toLp _
  refine ⟨fourier.symm f,?_,?_⟩
  · rw [LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [hf] with r hr h
    rw [hr,indicator_of_notMem h]
  rw [← fourier.norm_map (fourier.symm f - x),map_sub,LinearIsometryEquiv.apply_symm_apply,
    ← fourier.norm_map v,div_eq_inv_mul]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [fourier_velocity hd,Lp.coeFn_sub f g,hf] with r hr hs hx
  change ‖(f - g) r‖ ≤ _
  rw [hs,Pi.sub_apply,hx]
  by_cases h : r ∈ Icc (-R) R
  · rw [indicator_of_mem h,sub_self,norm_zero]
    positivity
  rw [indicator_of_notMem h,zero_sub,norm_neg,hr,norm_mul,norm_mul,norm_neg,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  have ha : R ≤ |r| := le_of_not_ge (fun he => h (abs_le.mp he))
  rw [inv_mul_eq_div]
  exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hR).mpr ha)

private theorem renormalize {x y : H} (hn : ‖x‖ = 1) (h : ‖y-x‖ < 1)
    (hp : Shift.Supported (Icc (-R) R) (fourier y)) :
    ∃ z : H, ‖z‖ = 1 ∧ Shift.Supported (Icc (-R) R) (fourier z) ∧
      ‖z-x‖ ≤ 2 * ‖y-x‖ := by
  have hy : ‖y‖ ≠ 0 := fun he => by
    rw [norm_eq_zero.mp he,zero_sub,norm_neg,hn] at h
    exact lt_irrefl _ h
  let c := (‖y‖:ℂ)⁻¹
  have hc : (‖y‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  have h₁ : ‖c • y‖ = 1 := by
    unfold c
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hy]
  refine ⟨c • y,h₁,?_,?_⟩
  · rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (fourier y),hp] with r hr hs h
    rw [hr,Pi.smul_apply,hs h,smul_zero]
  have hh : ‖c • y-y‖ ≤ ‖y-x‖ := by
    have he : c • y - y = ((1 - ‖y‖:ℝ):ℂ) • (c • y) := by
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,smul_smul,
        show (‖y‖:ℂ) * c = 1 from mul_inv_cancel₀ hc,one_smul]
    rw [he,norm_smul,h₁,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    simpa only [hn] using abs_norm_sub_norm_le y x
  exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans
    ((add_le_add hh le_rfl).trans_eq (by ring))

theorem approximate (hα : 0 < α) :
    ∃ y ξ : H, ‖y‖ = 1 ∧ ‖ξ‖ = 1 ∧ Shift.Supported (Icc (-1) 1) ξ ∧
      Shift.Supported (Icc (-(2 + 4/α)) (2 + 4/α)) (fourier y) ∧ ‖y-ξ‖ < α := by
  obtain ⟨ξ,v,hn,hp,hd,hv⟩ := normalized
  let R := 2 + 4/α
  have hR : 0 < R := by unfold R; positivity
  have h₂ : 2 < R := lt_add_of_pos_right _ (by positivity)
  obtain ⟨y,hs,he⟩ := truncate hR hd
  have hh : ‖y-ξ‖ < 1 :=
    he.trans_lt ((div_lt_one hR).mpr (hv.trans_lt h₂))
  obtain ⟨z,hz,hb,herr⟩ := renormalize hn hh hs
  refine ⟨z,ξ,hz,hn,hp,hb,herr.trans_lt ?_⟩
  have hw := (le_div_iff₀ hR).mp he
  have ha : α * R = 2*α + 4 := by unfold R; field_simp
  apply (mul_lt_mul_iff_left₀ hR).mp
  linarith only [ha,hw,hv,hα]

end Tent
#print axioms Tent.approximate
end ADM.Slice.Hardy

import SliceHardyEnergyRange

/-! # Exact approximate point spectrum for the positive-frequency generator
The test vectors belong to the actual domain of the strong generator.
-/
noncomputable section
namespace ADM.Slice.Hardy
open Filter MeasureTheory Gowdy.Weyl
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

open GroupLaw Set
variable {e : ℂ} {a b : ℝ}

/-- A norm-approximate energy eigenvalue. -/
def NearEnergy (e : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y : ↥(domain flow), ‖y.val‖ = 1 ∧ ‖energy flow y - e • y.val‖ < ε

theorem fourier_defect (y : ↥(domain flow)) (e : ℂ) :
    ∀ᵐ r : ℝ ∂volume,
      fourier (embed (energy flow y - e • y.val)) r = (r - e) * fourier (embed y.val) r := by
  let v := GroupLaw.velocity flow y
  let z := fourier (embed y.val)
  let h := fourier (embed v)
  have hd : HasDerivAt (fun s => flow s y.val) v 0 := domain_deriv y
  rw [energy_eq,map_sub,map_sub,map_smul,map_smul,map_smul,map_smul]
  filter_upwards [fourier_velocity (velocity_embed hd),Lp.coeFn_sub (Complex.I • h) (e • z),
    Lp.coeFn_smul Complex.I h,Lp.coeFn_smul e z] with r hr hs hi he
  change h r = -Complex.I * r * z r at hr
  change (Complex.I • h - e • z) r = (r-e) * z r
  rw [hs,Pi.sub_apply,hi,he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hr,
    ← mul_assoc,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul,sub_mul]

theorem defect_lower (y : ↥(domain flow)) (ha : 0 ≤ a) (h : ∀ r : ℝ, 0 ≤ r → a ≤ ‖(r:ℂ)-e‖) :
    a * ‖y.val‖ ≤ ‖energy flow y - e • y.val‖ := by
  let z := fourier (embed y.val)
  rw [← embed.norm_map y.val,← embed.norm_map (energy flow y - e • y.val),
    ← fourier.norm_map (embed y.val),← fourier.norm_map (embed (energy flow y - e • y.val)),
    ← abs_of_nonneg ha,← Real.norm_eq_abs,← Complex.norm_real,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [fourier_defect y e,Lp.coeFn_smul (a:ℂ) z,(mem_iff _).mp y.val.property]
    with r hr hs hp
  rw [hs,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,hr,norm_mul]
  rcases le_or_gt 0 r with hn|hn
  · exact mul_le_mul_of_nonneg_right (h r hn) (norm_nonneg _)
  specialize hp hn
  change z r = 0 at hp
  change a * ‖z r‖ ≤ _ * ‖z r‖
  simp [hp]

theorem defect_band (y : ↥(domain flow))
    (hp : Shift.Supported (Icc a (a+b)) (fourier (embed y.val))) :
    ‖energy flow y - (a:ℂ) • y.val‖ ≤ b * ‖y.val‖ := by
  rw [← embed.norm_map y.val,← embed.norm_map (energy flow y - (a:ℂ) • y.val),
    ← fourier.norm_map (embed y.val),← fourier.norm_map (embed (energy flow y - (a:ℂ) • y.val))]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [fourier_defect y a,hp] with r hr hs
  rw [hr,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  by_cases h : r ∈ Icc a (a+b)
  · rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    exact mul_le_mul_of_nonneg_right (by linarith [h.2]) (norm_nonneg _)
  rw [hs h,norm_zero,mul_zero,mul_zero]

theorem approximate_real (ha : 0 ≤ a) : NearEnergy a := by
  intro ε hε
  obtain ⟨x,w,hx,hd,hp⟩ := band_packet ha (lt_add_of_pos_right a (half_pos hε))
  let y : ↥(domain flow) := ⟨x,w,hd⟩
  let c : ℂ := (‖x‖:ℂ)⁻¹
  have hn : ‖c • x‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hx]
  refine ⟨c • y,hn,?_⟩
  have hs : Shift.Supported (Icc a (a+ε/2)) (fourier (embed (c • y).val)) := by
    rw [Submodule.coe_smul_of_tower,map_smul,map_smul]
    filter_upwards [Lp.coeFn_smul c (fourier (embed y.val)),hp] with r hr hz h
    change r ∉ Icc a (a+ε/2) → fourier (embed y.val) r = 0 at hz
    rw [hr,Pi.smul_apply,hz h,smul_zero]
  exact (defect_band _ hs).trans_lt (by rw [show ‖(c • y).val‖ = 1 from hn,mul_one]
                                        exact half_lt_self hε)

theorem near_iff (e : ℂ) : NearEnergy e ↔ 0 ≤ e.re ∧ e.im = 0 := by
  constructor
  · intro h
    have forbid (d : ℝ) (hd : 0 < d) (he : ∀ r : ℝ, 0 ≤ r → d ≤ ‖(r:ℂ)-e‖) : False := by
      obtain ⟨y,hy,hlt⟩ := h d hd
      have hle := defect_lower y hd.le he
      rw [hy,mul_one] at hle
      exact hlt.not_ge hle
    constructor
    · by_contra! hn
      refine forbid (-e.re) (neg_pos.mpr hn) fun r hr =>
        le_trans ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re,Complex.ofReal_re]
      exact le_trans (by linarith : -e.re ≤ r - e.re) (le_abs_self _)
    by_contra hn
    refine forbid |e.im| (abs_pos.mpr hn) fun r _ => le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg]
  rintro ⟨hr,hi⟩
  have he : (e.re : ℂ) = e := Complex.ext rfl hi.symm
  exact he ▸ approximate_real hr

#print axioms fourier_defect
#print axioms defect_lower
#print axioms defect_band
#print axioms approximate_real
#print axioms near_iff
end ADM.Slice.Hardy

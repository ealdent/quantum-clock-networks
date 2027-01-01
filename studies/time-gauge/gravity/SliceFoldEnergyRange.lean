import SliceFoldEnergy

/-! # Numerical range and approximate point spectrum on the full L² space -/
noncomputable section
namespace ADM.Slice.Fold
open Filter MeasureTheory Shift GroupLaw
open Gowdy.Weyl (fourier)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1200000

theorem attains_iff (t e : ℝ) : Attains flow t e ↔ 0 < e := by
  constructor
  · intro h
    obtain ⟨x,w,hx,hd,rfl⟩ := group.attains_translate h 0
    let v : ↥(domain flow) := ⟨x,⟨w,hd⟩⟩
    have hw : w = GroupLaw.velocity flow v := hd.unique (domain_deriv v)
    have hn : v.val ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
    rw [hw]
    exact (energy_pos v hn).trans_eq (group.expectation v).symm
  intro he
  obtain ⟨x,w,hx,hd,rfl⟩ := (Hardy.attains_iff t e).mpr he
  refine ⟨Hardy.embed x,Hardy.embed w,(Hardy.embed.norm_map x).trans hx,?_,?_⟩
  · simp only [right]
    exact (Hardy.embed.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  rw [right,← Hardy.intertwine,Hardy.embed.inner_map_map]

theorem lower_iff (e : ℝ) : Lower flow e ↔ e ≤ 0 := by
  rw [group.lower_iff]
  constructor
  · intro he
    by_contra! h
    exact (half_lt_self h).not_ge (he _ ((attains_iff 0 _).mpr (half_pos h)))
  intro he a ha
  exact he.trans ((attains_iff 0 a).mp ha).le

theorem right_energy (x : ↥(domain Hardy.flow)) :
    ∃ y : ↥(domain flow), y.val = Hardy.embed x.val ∧
      energy flow y = Hardy.embed (energy Hardy.flow x) := by
  apply (generator_iff _ _).mpr
  have hf := Hardy.fourier_defect x 0
  simp only [zero_smul,sub_zero] at hf
  filter_upwards [hf,(Hardy.mem_iff (Hardy.embed x.val)).mp x.val.property] with r hr hn
  rw [hr]
  rcases lt_or_ge r 0 with h|h
  · rw [hn h,mul_zero,mul_zero]
  rw [abs_of_nonneg h]

/-- A putative eigenvector would be supported at at most two points. -/
theorem no_eigen (x : ↥(domain flow)) (e : ℂ)
    (h : energy flow x = e • x.val) : x.val = 0 := by
  have hf := fourier_energy x
  rw [h,map_smul] at hf
  have hp : ∀ᵐ r : ℝ ∂volume, r ≠ e.re := by rw [ae_iff]; simp
  have hn : ∀ᵐ r : ℝ ∂volume, r ≠ -e.re := by rw [ae_iff]; simp
  apply fourier.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hf,hp,hn,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ),
    Lp.coeFn_smul e (fourier x.val)] with r hr he he' hz hs
  rw [hs,Pi.smul_apply,smul_eq_mul] at hr
  rw [hz]
  apply (mul_eq_mul_right_iff.mp hr).resolve_left
  intro h'
  have hi : e.re = |r| := congrArg Complex.re h'
  rcases le_or_gt 0 r with h₀|h₀
  · exact he (hi.trans (abs_of_nonneg h₀)).symm
  rw [hi,abs_of_neg h₀,neg_neg] at he'
  exact he' rfl

/-- Approximation by unit vectors in the strong generator domain. -/
def NearEnergy (e : ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ x : ↥(domain flow), ‖x.val‖ = 1 ∧ ‖energy flow x - e • x.val‖ < δ

theorem defect_lower (x : ↥(domain flow)) {e : ℂ} {d : ℝ}
    (h : ∀ r : ℝ, 0 ≤ r → d ≤ ‖(r:ℂ)-e‖) :
    d * ‖x.val‖ ≤ ‖energy flow x - e • x.val‖ := by
  by_cases hn : d < 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hn.le (norm_nonneg _)) (norm_nonneg _)
  rw [← fourier.norm_map x.val,← fourier.norm_map (energy flow x - e • x.val),
    ← abs_of_nonneg (le_of_not_gt hn),← Real.norm_eq_abs,← Complex.norm_real,
    ← norm_smul,map_sub,map_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [fourier_energy x,Lp.coeFn_smul (d:ℂ) (fourier x.val),
    Lp.coeFn_sub (fourier (energy flow x)) (e • fourier x.val),Lp.coeFn_smul e (fourier x.val)]
      with r hr hd hs he
  rw [hd,hs,Pi.smul_apply,Pi.sub_apply,hr,he,Pi.smul_apply,norm_smul,smul_eq_mul,← sub_mul,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_of_not_gt hn)]
  exact mul_le_mul_of_nonneg_right (h |r| (abs_nonneg _)) (norm_nonneg _)

theorem near_iff (e : ℂ) : NearEnergy e ↔ 0 ≤ e.re ∧ e.im = 0 := by
  constructor
  · intro h
    have forbid (d : ℝ) (hd : 0 < d) (he : ∀ r : ℝ, 0 ≤ r → d ≤ ‖(r:ℂ)-e‖) : False := by
      obtain ⟨x,hx,h₁⟩ := h d hd
      have h₂ := defect_lower x he
      rw [hx,mul_one] at h₂
      exact h₁.not_ge h₂
    constructor
    · by_contra! hn
      refine forbid (-e.re) (neg_pos.mpr hn) fun r hr =>
        le_trans ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re,Complex.ofReal_re]
      exact le_trans (by linarith : -e.re ≤ r - e.re) (le_abs_self _)
    by_contra hn
    refine forbid |e.im| (abs_pos.mpr hn) fun r _ => le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg]
  intro h δ hδ
  obtain ⟨x,hx,hr⟩ := (Hardy.near_iff e).mpr h δ hδ
  obtain ⟨y,hy,hE⟩ := right_energy x
  exact ⟨y,by rw [hy,Hardy.embed.norm_map,hx],
    by rw [hE,hy,← map_smul,← map_sub,Hardy.embed.norm_map]; exact hr⟩

#print axioms attains_iff
#print axioms lower_iff
#print axioms right_energy
#print axioms no_eigen
#print axioms near_iff
end ADM.Slice.Fold
